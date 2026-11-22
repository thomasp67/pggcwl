/**
 * Port Glasgow Golf Club - Handicap Allowance Comparison App
 * Isolated portal (/allowances/) for comparing Weekend Stableford & Winter League
 * standings across 100% (1.0), 95% (0.95), 90% (0.90), and 85% (0.85) handicap allowances.
 *
 * Position movement arrows (▲ / ▼) compare each player's rank at the active
 * allowance against their baseline rank at 100% (allowance = 1).
 */

(function () {
  'use strict';

  const ALLOWANCES = [1, 0.95, 0.9, 0.85];

  const DEFAULT_PRIZES_CONFIG = {
    sweep: {
      entryFee: 2.00,
      tiers: [
        { minEntrants: 16, shares: [0.50, 0.30, 0.20] },
        { minEntrants: 10, shares: [0.65, 0.35] }
      ]
    },
    magic2s: {
      entryFee: 1.00,
      eligibility: 'league_only'
    }
  };

  const state = {
    course: null,
    cutsConfig: null,
    prizesConfig: null,
    magic2sConfig: null,
    tabsConfig: null,
    fixturesConfig: null,
    members: [],
    weeksData: [],
    latestWeek: 0,

    // Active allowance index into ALLOWANCES (default 0 => 1.0 / 100%)
    allowanceIndex: 0,
    // Cache of computed competition results keyed by allowance value (1, 0.95, 0.9, 0.85)
    allowanceCache: new Map(),

    // UI State: Weekly Stableford
    selectedWeek: 0,
    weeklyLeagueFilter: 'all', // 'all' | 'league' | 'nonleague'
    weeklyScoreMode: 'points', // 'points' | 'gross' | 'nett' | 'par3'
    weeklySearch: '',
    weeklySortCol: 'pos',
    weeklySortDir: 'asc',

    // UI State: Winter League Leaderboard
    leaderboardWeek: 0,
    leaderboardScoreMode: 'points', // 'points' | 'gross' | 'nett' | 'par3'
    leaderboardSearch: '',
    leaderboardSortCol: 'pos',
    leaderboardSortDir: 'asc',

    // Active computed dataset pointers (for current allowance)
    processedMembers: new Map(),
    weeklyResults: new Map(),
    magic2sHistory: []
  };

  const elements = {};

  // =========================================================================
  // UTILITY HELPERS
  // =========================================================================

  function round1(num) {
    return Math.round((Number(num) || 0) * 10) / 10;
  }

  function escapeHtml(str) {
    if (str === null || str === undefined) return '';
    return String(str)
      .replace(/&/g, '&amp;')
      .replace(/</g, '&lt;')
      .replace(/>/g, '&gt;')
      .replace(/"/g, '&quot;')
      .replace(/'/g, '&#039;');
  }

  function formatAllowanceShort(val) {
    const pct = Math.round(val * 100);
    return `${pct}% (${val === 1 ? '1.00' : val.toFixed(2).replace(/0$/, '')})`;
  }

  function getCurrentAllowance() {
    return ALLOWANCES[state.allowanceIndex] !== undefined ? ALLOWANCES[state.allowanceIndex] : 1;
  }

  function formatPlayerHci(hci, strokes) {
    const parts = [];
    if (hci !== undefined && hci !== null && !isNaN(Number(hci))) {
      const numHci = Number(hci);
      parts.push(numHci < 0 ? `+${Math.abs(numHci).toFixed(1)}` : numHci.toFixed(1));
    }
    if (strokes !== undefined && strokes !== null && !isNaN(Number(strokes))) {
      const numStrokes = Number(strokes);
      parts.push(numStrokes < 0 ? `(+${Math.abs(numStrokes)})` : `(${numStrokes})`);
    }
    return parts.join(' ');
  }

  function formatInfoTextHtml(text) {
    if (!text) return '';
    const lines = String(text).split('\n').map(l => l.trim()).filter(Boolean);
    if (lines.length <= 1) return escapeHtml(text);
    return lines
      .map((line, i) => {
        const sep = i < lines.length - 1 ? '<span class="info-mobile-sep"> &bull; </span>' : '';
        return `<span class="info-line">${escapeHtml(line)}</span>${sep}`;
      })
      .join('');
  }

  // =========================================================================
  // CALCULATION ENGINES (Parameterized by Handicap Allowance)
  // =========================================================================

  /**
   * Calculate Playing Handicap according to WHS Course Handicap Formula:
   * Playing Handicap = min(strokeLimit, round(allowance * (HCI * (Slope / 113) + (CourseRating - Par))))
   */
  function calculatePlayingHandicap(hci, course, allowanceOverride) {
    if (hci === null || hci === undefined || isNaN(hci)) return 0;
    const allowance = allowanceOverride !== undefined
      ? allowanceOverride
      : (course && course.allowance !== undefined ? course.allowance : 1.0);
    if (!course) return Math.min(36, Math.max(0, Math.round(allowance * hci)));
    const slopeRating = course.slopeRating !== undefined ? course.slopeRating : 113;
    const courseRating = course.courseRating !== undefined ? course.courseRating : 67.0;
    const par = course.par !== undefined ? course.par : 67;
    const strokeLimit = course.strokeLimit !== undefined ? course.strokeLimit : 36;
    const raw = allowance * (hci * (slopeRating / 113) + (courseRating - par));
    return Math.min(strokeLimit, Math.round(raw));
  }

  function getAdHocCutForPlayer(memberId, weekNum) {
    if (!state.cutsConfig || !Array.isArray(state.cutsConfig.adHocCuts)) return 0.0;
    const mIdStr = String(memberId).trim();
    const w = Number(weekNum) || 1;
    let netCut = 0.0;
    for (let i = 0; i < state.cutsConfig.adHocCuts.length; i++) {
      const entry = state.cutsConfig.adHocCuts[i];
      if (String(entry.memberId).trim() === mIdStr) {
        const startW = typeof entry.startWeek === 'number' ? entry.startWeek : 1;
        const duration = typeof entry.durationWeeks === 'number' ? entry.durationWeeks : 20;
        const endW = typeof entry.endWeek === 'number' ? entry.endWeek : (startW + duration - 1);
        if (w >= startW && w <= endW) {
          const cutVal = typeof entry.cut === 'number' ? entry.cut : (parseFloat(entry.cut) || 0);
          netCut += cutVal;
        }
      }
    }
    return round1(netCut);
  }

  function calculateCut(totalPoints, activeHCI, cutsConfig) {
    if (!cutsConfig) return 0.0;

    const increasePts = cutsConfig.increasePoints !== undefined ? cutsConfig.increasePoints : 30;
    const increaseAdj = cutsConfig.increaseAdjustment !== undefined ? cutsConfig.increaseAdjustment : 0.1;
    const triggerPts = cutsConfig.triggerPoints !== undefined ? cutsConfig.triggerPoints : 36;
    const capPts = cutsConfig.bufferCapPoints !== undefined ? cutsConfig.bufferCapPoints : 43;
    const defaultCutPerPt = cutsConfig.defaultCutPerPoint !== undefined ? Math.abs(cutsConfig.defaultCutPerPoint) : 0.1;

    if (increasePts !== null && totalPoints < increasePts) {
      return round1(Math.abs(increaseAdj));
    }
    if (totalPoints < triggerPts) {
      return 0.0;
    }

    let tier = null;
    if (Array.isArray(cutsConfig.tiers) && cutsConfig.tiers.length > 0) {
      tier = cutsConfig.tiers.find(t => activeHCI >= t.minHci - 0.001 && activeHCI <= t.maxHci + 0.001);
      if (!tier) {
        tier = activeHCI < cutsConfig.tiers[0].minHci
          ? cutsConfig.tiers[0]
          : cutsConfig.tiers[cutsConfig.tiers.length - 1];
      }
    }

    const tierNum = tier ? (tier.tier || 1) : 1;
    const baseCut = tier && tier.baseCut !== undefined ? Math.abs(tier.baseCut) : (tierNum * 0.1);
    const cutPerPoint = tier && tier.cutPerPoint !== undefined ? Math.abs(tier.cutPerPoint) : defaultCutPerPt;
    const capCut = tier && tier.capCut !== undefined ? -Math.abs(tier.capCut) : -Math.abs(1.0 + (tierNum - 1) * 0.2);

    if (totalPoints >= capPts) {
      return round1(capCut);
    }

    const pointsOver = totalPoints - triggerPts;
    const rawCut = -(baseCut + pointsOver * cutPerPoint);
    return round1(Math.max(capCut, rawCut));
  }

  function getWeeklyCutDetails(r, weekNumOverride) {
    const weeklyPerfCut = round1(r.cut || 0);
    const weekNum = weekNumOverride !== undefined ? weekNumOverride : r.weekNum;
    let adHocCut = 0;
    if (r.memberId && weekNum) {
      const adHocThisWk = getAdHocCutForPlayer(r.memberId, weekNum);
      const adHocNextWk = getAdHocCutForPlayer(r.memberId, weekNum + 1);
      adHocCut = round1(adHocNextWk - adHocThisWk);
    } else if (r.adHocCut !== undefined && r.adHocCut !== null) {
      adHocCut = r.adHocCut;
    }
    return {
      weeklyPerfCut,
      adHocCut,
      combinedCut: round1(weeklyPerfCut + adHocCut)
    };
  }

  function assignWeeklyRanks(results) {
    results.sort((a, b) => {
      if (b.stablefordTotal !== a.stablefordTotal) return b.stablefordTotal - a.stablefordTotal;
      if (b.b9 !== a.b9) return b.b9 - a.b9;
      if (b.b6 !== a.b6) return b.b6 - a.b6;
      if (b.b3 !== a.b3) return b.b3 - a.b3;
      if (b.h18 !== a.h18) return b.h18 - a.h18;
      return a.name.localeCompare(b.name);
    });

    const sweepCfg = (state.prizesConfig && state.prizesConfig.sweep) ? state.prizesConfig.sweep : DEFAULT_PRIZES_CONFIG.sweep;
    const sweepFee = (sweepCfg && typeof sweepCfg.entryFee === 'number') ? sweepCfg.entryFee : 2.00;
    const entrantsCount = results.length;
    const totalPot = entrantsCount * sweepFee;

    let prizePcts = [];
    const tiers = (sweepCfg && Array.isArray(sweepCfg.tiers)) ? sweepCfg.tiers : DEFAULT_PRIZES_CONFIG.sweep.tiers;
    for (const t of tiers) {
      if (entrantsCount >= t.minEntrants) {
        prizePcts = t.shares;
        break;
      }
    }

    let i = 0;
    while (i < results.length) {
      let j = i + 1;
      while (
        j < results.length &&
        results[j].stablefordTotal === results[i].stablefordTotal &&
        results[j].b9 === results[i].b9 &&
        results[j].b6 === results[i].b6 &&
        results[j].b3 === results[i].b3 &&
        results[j].h18 === results[i].h18
      ) {
        j++;
      }

      const tiedGroupSize = j - i;
      const rankStr = tiedGroupSize > 1 ? `T${i + 1}` : `${i + 1}`;

      let playerPrize = 0;
      if (i < prizePcts.length && totalPot > 0) {
        let groupPctSum = 0;
        for (let p = i; p < Math.min(j, prizePcts.length); p++) {
          groupPctSum += prizePcts[p];
        }
        playerPrize = Math.round(((groupPctSum / tiedGroupSize) * totalPot) * 100) / 100;
      }

      for (let k = i; k < j; k++) {
        results[k].pos = rankStr;
        results[k].numericRank = i + 1;
        results[k].prizeMoney = playerPrize;
      }
      i = j;
    }
  }

  function calculateMagic2sForDataset(weeklyResults) {
    const m2Cfg = (state.prizesConfig && state.prizesConfig.magic2s) ? state.prizesConfig.magic2s : DEFAULT_PRIZES_CONFIG.magic2s;
    const fee = (m2Cfg && typeof m2Cfg.entryFee === 'number') ? m2Cfg.entryFee : 1.00;
    const draws = (state.magic2sConfig && Array.isArray(state.magic2sConfig.draws)) ? state.magic2sConfig.draws : [];

    let rollover = 0;
    const holes = (state.course && Array.isArray(state.course.holes)) ? state.course.holes : [];

    state.weeksData.forEach(weekObj => {
      const w = weekObj.weekNum;
      const results = weeklyResults.get(w) || [];
      const leagueEntrants = results.filter(r => r.inLeague);
      const weekPot = Math.round((leagueEntrants.length * fee + rollover) * 100) / 100;

      const drawObj = draws.find(d => d.week === w);
      const drawnHoles = drawObj && Array.isArray(drawObj.holes) ? drawObj.holes : [];

      const qualifyingWinners = [];
      results.forEach(r => {
        if (!r.inLeague || !r.grossScores) return;
        let count = 0;
        for (let idx = 0; idx < 18; idx++) {
          const g = r.grossScores[idx];
          if (g === 2) {
            const holeDef = holes[idx];
            const holeNum = idx + 1;
            const isPar3 = holeDef ? holeDef.par === 3 : false;
            if (!isPar3 || drawnHoles.includes(holeNum)) {
              count++;
            }
          }
        }
        if (count > 0) {
          qualifyingWinners.push({ result: r, count });
        }
      });

      const totalShares = qualifyingWinners.reduce((sum, item) => sum + item.count, 0);
      if (totalShares > 0 && weekPot > 0) {
        const perShare = Math.round((weekPot / totalShares) * 100) / 100;
        qualifyingWinners.forEach(({ result, count }) => {
          result.magic2sPrize = Math.round((perShare * count) * 100) / 100;
        });
        rollover = 0;
      } else {
        rollover = weekPot;
      }
    });
  }

  /**
   * Run the full chronological season simulation for a specific handicap allowance.
   */
  function computeForAllowance(allowance) {
    if (state.allowanceCache.has(allowance)) {
      return state.allowanceCache.get(allowance);
    }

    const processedMembers = new Map();
    const weeklyResults = new Map();

    const memberMap = new Map();
    state.members.forEach(m => {
      memberMap.set(String(m.memberId), {
        memberId: String(m.memberId),
        name: m.name,
        origHCI: round1(m.origHCI),
        inLeague: Boolean(m.inLeague),
        activeHCI: round1(m.origHCI),
        cumulativeCuts: 0.0,
        weeklyCuts: new Map(),
        weeklyScores: new Map(),
        weeklyRounds: new Map(),
        leagueScores: []
      });
    });

    state.weeksData.forEach(weekObj => {
      const w = weekObj.weekNum;
      const weekRoundResults = [];
      const cardMap = new Map();
      weekObj.rounds.forEach(card => {
        cardMap.set(String(card.memberId), card);
      });

      memberMap.forEach((player, mId) => {
        const adHocCut = getAdHocCutForPlayer(mId, w);
        const enteringHCI = round1(player.origHCI + player.cumulativeCuts + adHocCut);
        player.activeHCI = enteringHCI;

        const playingHcap = calculatePlayingHandicap(enteringHCI, state.course, allowance);

        if (cardMap.has(mId)) {
          const card = cardMap.get(mId);
          const grossScores = card.gross || [];
          const playedDay = card.day || card.playedDay || '';

          const holePoints = [];
          const holeStrokes = [];
          let grossTotal = 0;
          let stablefordTotal = 0;

          state.course.holes.forEach((hole, idx) => {
            const gross = grossScores[idx] !== undefined ? grossScores[idx] : 0;
            grossTotal += gross;

            const strokes = Math.floor(playingHcap / 18) + (playingHcap % 18 >= hole.si ? 1 : 0);
            holeStrokes.push(strokes);

            let pts = 0;
            if (gross > 0) {
              pts = Math.max(0, hole.par + strokes - gross + 2);
            }
            holePoints.push(pts);
            stablefordTotal += pts;
          });

          const b9 = holePoints.slice(9, 18).reduce((a, b) => a + b, 0);
          const b6 = holePoints.slice(12, 18).reduce((a, b) => a + b, 0);
          const b3 = holePoints.slice(15, 18).reduce((a, b) => a + b, 0);
          const h18 = holePoints[17] || 0;

          const cutVal = calculateCut(stablefordTotal, enteringHCI, state.cutsConfig);

          player.weeklyCuts.set(w, cutVal);
          player.weeklyScores.set(w, stablefordTotal);
          player.cumulativeCuts = round1(player.cumulativeCuts + cutVal);

          if (player.inLeague) {
            player.leagueScores.push({ weekNum: w, points: stablefordTotal });
          }

          const roundResult = {
            memberId: mId,
            name: player.name,
            inLeague: player.inLeague,
            weekNum: w,
            enteringHCI,
            playingHcap,
            grossScores,
            grossTotal,
            stablefordTotal,
            points: stablefordTotal,
            b9,
            b6,
            b3,
            h18,
            holePoints,
            holeStrokes,
            cut: cutVal,
            adHocCut,
            prizeMoney: 0,
            magic2sPrize: 0,
            day: playedDay
          };

          player.weeklyRounds.set(w, roundResult);
          weekRoundResults.push(roundResult);
        } else {
          player.weeklyCuts.set(w, null);
          player.weeklyScores.set(w, null);
        }
      });

      assignWeeklyRanks(weekRoundResults);
      weeklyResults.set(w, weekRoundResults);
    });

    memberMap.forEach((v, k) => processedMembers.set(k, v));
    calculateMagic2sForDataset(weeklyResults);

    const dataset = { processedMembers, weeklyResults };
    state.allowanceCache.set(allowance, dataset);
    return dataset;
  }

  function activateAllowance(allowance) {
    const dataset = computeForAllowance(allowance);
    state.processedMembers = dataset.processedMembers;
    state.weeklyResults = dataset.weeklyResults;
  }

  // =========================================================================
  // LEADERBOARD CALCULATION (Parameterised by dataset)
  // =========================================================================

  function getPreparedLeaderboard(asOfWeek, allowanceOverride) {
    const allowance = allowanceOverride !== undefined ? allowanceOverride : getCurrentAllowance();
    const dataset = computeForAllowance(allowance);
    const targetWeek = asOfWeek !== undefined && asOfWeek !== null
      ? parseInt(asOfWeek, 10)
      : (state.leaderboardWeek || state.latestWeek);

    const leaguePlayers = [];

    dataset.processedMembers.forEach(player => {
      if (!player.inLeague) return;

      const eligibleScores = player.leagueScores.filter(s => s.weekNum <= targetWeek);
      const roundsCount = eligibleScores.length;
      const sortedScores = [...eligibleScores].sort((a, b) => b.points - a.points || a.weekNum - b.weekNum);
      const best10 = sortedScores.slice(0, 10);
      const totalScore = roundsCount > 0 ? best10.reduce((sum, s) => sum + s.points, 0) : null;

      let enteringCuts = 0;
      for (let w = 1; w < targetWeek; w++) {
        const c = player.weeklyCuts.get(w);
        if (c !== null && c !== undefined) enteringCuts += c;
      }
      enteringCuts = round1(enteringCuts);
      const adHocEntering = getAdHocCutForPlayer(player.memberId, targetWeek);
      const enteringHCI = round1(player.origHCI + enteringCuts + adHocEntering);

      let cumCuts = enteringCuts;
      const thisCut = player.weeklyCuts.get(targetWeek);
      if (thisCut !== null && thisCut !== undefined) {
        cumCuts = round1(cumCuts + thisCut);
      }
      const nextWeek = targetWeek + 1;
      const adHocTarget = getAdHocCutForPlayer(player.memberId, targetWeek);
      const adHocNext = getAdHocCutForPlayer(player.memberId, nextWeek);
      const effectiveAdHoc = targetWeek >= 20 ? adHocTarget : (adHocNext !== 0 ? adHocNext : adHocTarget);
      const totalCutsCombined = round1(cumCuts + effectiveAdHoc);
      const currentHCI = round1(player.origHCI + totalCutsCombined);

      const roundAtWeek = player.weeklyRounds ? player.weeklyRounds.get(targetWeek) : null;
      const playingStrokes = calculatePlayingHandicap(currentHCI, state.course, allowance);

      const allPointsSum = eligibleScores.reduce((sum, s) => sum + s.points, 0);
      const avgScore = roundsCount > 0 ? (allPointsSum / roundsCount).toFixed(1) : '-';
      const countingAvg = (roundsCount > 0 && totalScore !== null && best10.length > 0)
        ? (totalScore / best10.length).toFixed(1)
        : '-';

      let sweepMoney = 0;
      let magic2sMoney = 0;
      player.weeklyRounds.forEach((r, wNum) => {
        if (wNum <= targetWeek) {
          sweepMoney += (r.prizeMoney || 0);
          magic2sMoney += (r.magic2sPrize || 0);
        }
      });
      const totalMoneyWon = Math.round((sweepMoney + magic2sMoney) * 100) / 100;

      // Mode metrics (gross / nett / par3)
      const modeRounds = [];
      player.weeklyRounds.forEach((r, wNum) => {
        if (wNum > targetWeek) return;
        const hasFull = r.grossScores && r.grossScores.length >= 18 && !r.grossScores.some(g => !g || g <= 0);
        const grossVal = hasFull ? r.grossTotal : null;
        const nettVal = hasFull ? (r.grossTotal - (r.playingHcap || 0)) : null;
        const par3Val = getPar3PointsTotal(r);
        modeRounds.push({
          weekNum: wNum,
          points: r.stablefordTotal,
          gross: grossVal,
          nett: nettVal,
          par3: par3Val
        });
      });

      const mode = state.leaderboardScoreMode || 'points';
      let modeMetrics;
      if (mode === 'points') {
        modeMetrics = {
          best10,
          total: totalScore,
          roundsCount,
          allSum: allPointsSum,
          avgScore,
          countingAvg
        };
      } else {
        const key = mode; // 'gross' | 'nett' | 'par3'
        const valid = modeRounds.filter(m => m[key] !== null && m[key] !== undefined);
        const sorted = [...valid].sort((a, b) => {
          return key === 'par3'
            ? (b[key] - a[key] || a.weekNum - b.weekNum)
            : (a[key] - b[key] || a.weekNum - b.weekNum);
        });
        const mBest10 = sorted.slice(0, 10).map(m => ({ weekNum: m.weekNum, points: m[key] }));
        const mTotal = valid.length > 0 ? mBest10.reduce((s, x) => s + x.points, 0) : null;
        const mAllSum = valid.reduce((s, x) => s + x[key], 0);
        const mAvg = valid.length > 0 ? (mAllSum / valid.length).toFixed(1) : '-';
        const mCountAvg = (valid.length > 0 && mTotal !== null && mBest10.length > 0)
          ? (mTotal / mBest10.length).toFixed(1)
          : '-';
        modeMetrics = {
          best10: mBest10,
          total: mTotal,
          roundsCount: valid.length,
          allSum: mAllSum,
          avgScore: mAvg,
          countingAvg: mCountAvg
        };
      }

      leaguePlayers.push({
        memberId: player.memberId,
        name: player.name,
        origHCI: player.origHCI,
        enteringHCI,
        currentHCI,
        playingStrokes,
        totalCuts: totalCutsCombined,
        rounds: roundsCount,
        best10,
        totalScore,
        avgScore,
        countingAvg,
        sweepMoney: Math.round(sweepMoney * 100) / 100,
        magic2sMoney: Math.round(magic2sMoney * 100) / 100,
        totalMoneyWon,
        weeklyRounds: player.weeklyRounds,
        _modeMetrics: modeMetrics
      });
    });

    // Sort by Stableford Best 10 (always determines official League position)
    leaguePlayers.sort((a, b) => {
      const aPlayed = a.rounds > 0 ? 1 : 0;
      const bPlayed = b.rounds > 0 ? 1 : 0;
      if (bPlayed !== aPlayed) return bPlayed - aPlayed;
      if (a.rounds === 0 && b.rounds === 0) return a.name.localeCompare(b.name);

      if (b.totalScore !== a.totalScore) return b.totalScore - a.totalScore;
      for (let i = 0; i < 10; i++) {
        const aVal = a.best10[i] ? a.best10[i].points : -1;
        const bVal = b.best10[i] ? b.best10[i].points : -1;
        if (bVal !== aVal) return bVal - aVal;
      }
      return a.name.localeCompare(b.name);
    });

    // Assign official positions with tie detection
    let idx = 0;
    while (idx < leaguePlayers.length) {
      if (leaguePlayers[idx].rounds === 0) {
        leaguePlayers[idx].pos = '-';
        leaguePlayers[idx].numericRank = 9999;
        idx++;
        continue;
      }
      let j = idx + 1;
      while (j < leaguePlayers.length && leaguePlayers[j].rounds > 0 && leaguePlayers[j].totalScore === leaguePlayers[idx].totalScore) {
        let identical = true;
        for (let k = 0; k < 10; k++) {
          const v1 = leaguePlayers[idx].best10[k] ? leaguePlayers[idx].best10[k].points : -1;
          const v2 = leaguePlayers[j].best10[k] ? leaguePlayers[j].best10[k].points : -1;
          if (v1 !== v2) {
            identical = false;
            break;
          }
        }
        if (!identical) break;
        j++;
      }
      const tiedSize = j - idx;
      const rankStr = tiedSize > 1 ? `T${idx + 1}` : `${idx + 1}`;
      for (let k = idx; k < j; k++) {
        leaguePlayers[k].pos = rankStr;
        leaguePlayers[k].numericRank = idx + 1;
      }
      idx = j;
    }

    return leaguePlayers;
  }

  // =========================================================================
  // RENDERING HELPERS (Chips, Tooltips, Badges)
  // =========================================================================

  function isPar3Hole(holeIndex) {
    if (!state.course || !Array.isArray(state.course.holes) || !state.course.holes[holeIndex]) return false;
    return state.course.holes[holeIndex].par === 3;
  }

  function getPar3PointsTotal(round) {
    if (!round || !Array.isArray(round.holePoints) || round.holePoints.length < 18) return null;
    let sum = 0;
    for (let h = 0; h < 18; h++) {
      if (isPar3Hole(h)) {
        sum += Number(round.holePoints[h]) || 0;
      }
    }
    return sum;
  }

  function renderPointChip(pt) {
    if (pt === undefined || pt === null || pt === '-') {
      return `<span style="color: var(--text-light);">-</span>`;
    }
    const num = Number(pt);
    if (isNaN(num)) {
      return `<span>${escapeHtml(String(pt))}</span>`;
    }
    let colorClass = 'pt-0';
    if (num === 0) colorClass = 'pt-0';
    else if (num === 1) colorClass = 'pt-1';
    else if (num === 2) colorClass = 'pt-2';
    else if (num === 3) colorClass = 'pt-3';
    else if (num === 4) colorClass = 'pt-4';
    else if (num >= 5) colorClass = 'pt-5';
    return `<span class="pt-chip ${colorClass}">${num}</span>`;
  }

  function renderGrossScoreChip(gross, holePar) {
    if (gross === undefined || gross === null || gross === '-' || gross === 0) {
      return `<span class="gross-chip gross-nr" title="No Return">NR</span>`;
    }
    const num = Number(gross);
    if (isNaN(num) || num <= 0) {
      return `<span class="gross-chip gross-nr" title="No Return">NR</span>`;
    }
    const par = Number(holePar);
    let colorClass = 'gross-par';
    if (!isNaN(par)) {
      const diff = num - par;
      if (diff <= -2) colorClass = 'gross-eagle';
      else if (diff === -1) colorClass = 'gross-birdie';
      else if (diff === 0) colorClass = 'gross-par';
      else if (diff === 1) colorClass = 'gross-bogey';
      else colorClass = 'gross-double-plus';
    }
    return `<span class="gross-chip ${colorClass}">${num}</span>`;
  }

  function buildHoleTooltip(round, holeIndex) {
    const hole = (state.course && state.course.holes) ? state.course.holes[holeIndex] : null;
    const par = hole ? hole.par : '-';
    const si = hole ? hole.si : '-';
    const gross = (round.grossScores && round.grossScores[holeIndex] !== undefined) ? round.grossScores[holeIndex] : '-';
    const strokes = (round.holeStrokes && round.holeStrokes[holeIndex] !== undefined) ? round.holeStrokes[holeIndex] : 0;
    const pt = (round.holePoints && round.holePoints[holeIndex] !== undefined) ? round.holePoints[holeIndex] : '-';
    return `Hole ${holeIndex + 1} (Par ${par}, Stroke Index ${si}) • Gross: ${gross} • Strokes: ${strokes} • ${pt} pts`;
  }

  function getScoreHeatmapClass(points) {
    if (typeof points !== 'number' || isNaN(points)) return 'score-empty';
    if (points >= 40) return 'score-hm-40';
    if (points >= 37) return 'score-hm-37';
    if (points >= 34) return 'score-hm-34';
    if (points >= 31) return 'score-hm-31';
    if (points >= 28) return 'score-hm-28';
    if (points === 27) return 'score-hm-27';
    if (points >= 24) return 'score-hm-24';
    return 'score-hm-low';
  }

  function getLeaderboardChipHeatmapClass(val, mode) {
    if (typeof val !== 'number' || isNaN(val)) return 'score-empty';
    if (mode === 'par3') {
      if (val >= 15) return 'score-hm-40';
      if (val >= 14) return 'score-hm-37';
      if (val >= 13) return 'score-hm-34';
      if (val >= 12) return 'score-hm-31';
      if (val >= 11) return 'score-hm-28';
      if (val === 10) return 'score-hm-27';
      if (val >= 9) return 'score-hm-24';
      return 'score-hm-low';
    }
    if (mode === 'gross' || mode === 'nett') {
      const coursePar = (state.course && state.course.par) ? Number(state.course.par) : 67;
      const diff = val - coursePar;
      if (diff <= -2) return 'score-hm-40';
      if (diff <= 0) return 'score-hm-37';
      if (diff <= 3) return 'score-hm-34';
      if (diff <= 6) return 'score-hm-31';
      if (diff <= 9) return 'score-hm-28';
      if (diff <= 12) return 'score-hm-27';
      if (diff <= 16) return 'score-hm-24';
      return 'score-hm-low';
    }
    return getScoreHeatmapClass(val);
  }

  function buildBaselineRankChip(currentRank, baselineRank, allowance) {
    if (allowance === 1 || currentRank >= 9999 || baselineRank === undefined || baselineRank >= 9999) {
      return { html: '', titleSuffix: allowance === 1 ? ' (Baseline 100%)' : '' };
    }
    const diff = baselineRank - currentRank;
    if (diff > 0) {
      return {
        html: ` <span class="rank-change-chip rank-change-up" title="Up ${diff} place${diff > 1 ? 's' : ''} vs 100% allowance">▲${diff}</span>`,
        titleSuffix: ` (▲ Up ${diff} place${diff > 1 ? 's' : ''} vs 100% allowance)`
      };
    }
    if (diff < 0) {
      const absDiff = Math.abs(diff);
      return {
        html: ` <span class="rank-change-chip rank-change-down" title="Down ${absDiff} place${absDiff > 1 ? 's' : ''} vs 100% allowance">▼${absDiff}</span>`,
        titleSuffix: ` (▼ Down ${absDiff} place${absDiff > 1 ? 's' : ''} vs 100% allowance)`
      };
    }
    return {
      html: '',
      titleSuffix: ' (Same position as 100% allowance)'
    };
  }

  /**
   * Format points difference vs 100% allowance for the DIFF column.
   */
  function formatPointsDiffHtml(diff, allowance) {
    if (allowance === 1 || diff === null || diff === undefined || isNaN(diff)) {
      return `<span class="pts-diff-zero">-</span>`;
    }
    if (diff > 0) {
      return `<span class="pts-diff-pos" title="+${diff} pts vs 100% allowance">+${diff}</span>`;
    }
    if (diff < 0) {
      return `<span class="pts-diff-neg" title="${diff} pts vs 100% allowance">${diff}</span>`;
    }
    return `<span class="pts-diff-zero" title="0 pts difference vs 100% allowance">0</span>`;
  }

  // =========================================================================
  // ALLOWANCE NAVIGATION CONTROLS
  // =========================================================================

  function updateAllowanceControlsUI() {
    const allowance = getCurrentAllowance();
    const labelText = formatAllowanceShort(allowance);
    const atMinIdx = state.allowanceIndex <= 0;
    const atMaxIdx = state.allowanceIndex >= ALLOWANCES.length - 1;
    const isReduced = allowance !== 1;

    if (elements.metaAllowance) {
      elements.metaAllowance.textContent = `${Math.round(allowance * 100)}%`;
    }

    const pairs = [
      {
        group: elements.weeklyAllowanceGroup,
        label: elements.weeklyAllowanceLabel,
        prev: elements.btnWeeklyAllowancePrev,
        next: elements.btnWeeklyAllowanceNext
      },
      {
        group: elements.leaderboardAllowanceGroup,
        label: elements.leaderboardAllowanceLabel,
        prev: elements.btnLeaderboardAllowancePrev,
        next: elements.btnLeaderboardAllowanceNext
      }
    ];

    pairs.forEach(p => {
      if (p.label) p.label.textContent = labelText;
      if (p.prev) p.prev.disabled = atMinIdx;
      if (p.next) p.next.disabled = atMaxIdx;
      if (p.group) p.group.classList.toggle('is-reduced', isReduced);
    });
  }

  function stepAllowance(delta) {
    const nextIdx = state.allowanceIndex + delta;
    if (nextIdx < 0 || nextIdx >= ALLOWANCES.length) return;
    state.allowanceIndex = nextIdx;
    activateAllowance(getCurrentAllowance());
    updateAllowanceControlsUI();
    renderWeeklyTable();
    renderLeaderboardTable();
  }

  // =========================================================================
  // TAB 1: WEEKEND STABLEFORD RENDERING & DRAWER
  // =========================================================================

  function populateWeekSelector() {
    if (!elements.weekSelect) return;
    elements.weekSelect.innerHTML = '';
    if (state.weeksData.length === 0) {
      const opt = document.createElement('option');
      opt.value = 0;
      opt.textContent = 'No weeks recorded';
      elements.weekSelect.appendChild(opt);
      return;
    }
    state.weeksData.forEach(w => {
      const opt = document.createElement('option');
      opt.value = w.weekNum;
      opt.textContent = `Week ${w.weekNum}`;
      if (w.weekNum === state.selectedWeek) opt.selected = true;
      elements.weekSelect.appendChild(opt);
    });
    updateWeeklyNavButtons();
  }

  function updateWeeklyNavButtons() {
    const currentWeek = state.selectedWeek || state.latestWeek;
    if (elements.btnWeeklyPrev) elements.btnWeeklyPrev.disabled = currentWeek <= 1;
    if (elements.btnWeeklyNext) elements.btnWeeklyNext.disabled = currentWeek >= state.latestWeek;
    if (elements.weekSelect && elements.weekSelect.value !== String(currentWeek)) {
      elements.weekSelect.value = String(currentWeek);
    }
  }

  function updateWeeklyLeagueFilterUI() {
    const chk = elements.weeklyHideNonLeague;
    const txt = document.getElementById('weekly-league-filter-text');
    if (!chk) return;
    if (state.weeklyLeagueFilter === 'league') {
      chk.checked = true;
      chk.indeterminate = false;
      if (txt) txt.textContent = '🏆 League Only';
    } else if (state.weeklyLeagueFilter === 'nonleague') {
      chk.checked = false;
      chk.indeterminate = true;
      if (txt) txt.textContent = '👤 Non-League Only';
    } else {
      chk.checked = false;
      chk.indeterminate = false;
      if (txt) txt.textContent = '👥 All Players';
    }
  }

  function updateWeeklyScoreModeUI() {
    const chk = elements.weeklyShowGross;
    const txt = document.getElementById('weekly-score-mode-text');
    if (!chk) return;
    const mode = state.weeklyScoreMode || 'points';
    if (mode === 'gross') {
      chk.checked = true;
      chk.indeterminate = false;
      if (txt) txt.textContent = '🏌️ Gross';
    } else if (mode === 'nett') {
      chk.checked = false;
      chk.indeterminate = true;
      if (txt) txt.textContent = '📉 Nett';
    } else if (mode === 'par3') {
      chk.checked = true;
      chk.indeterminate = true;
      if (txt) txt.textContent = '🎯 Par 3';
    } else {
      chk.checked = false;
      chk.indeterminate = false;
      if (txt) txt.textContent = '⭐ Stableford';
    }
    const totLabel = document.querySelector('#weekly-table th[data-sort="total"] .th-label');
    if (totLabel) {
      totLabel.textContent = mode === 'gross' ? 'GRS' : (mode === 'nett' ? 'NET' : (mode === 'par3' ? 'P3' : 'TOT'));
    }
  }

  function getWeeklyPointsDiff(r, baseRound, mode) {
    if (!baseRound) return null;
    if (mode === 'gross') return 0;
    if (mode === 'nett') {
      const incA = !r.grossScores || r.grossScores.length < 18 || r.grossScores.some(g => !g || g <= 0);
      const incB = !baseRound.grossScores || baseRound.grossScores.length < 18 || baseRound.grossScores.some(g => !g || g <= 0);
      if (incA || incB) return null;
      return (r.grossTotal - (r.playingHcap || 0)) - (baseRound.grossTotal - (baseRound.playingHcap || 0));
    }
    if (mode === 'par3') {
      const p3A = getPar3PointsTotal(r);
      const p3B = getPar3PointsTotal(baseRound);
      if (p3A === null || p3B === null) return null;
      return p3A - p3B;
    }
    return r.stablefordTotal - baseRound.stablefordTotal;
  }

  function renderWeeklyTable() {
    const weekNum = state.selectedWeek || state.latestWeek;
    const allowance = getCurrentAllowance();
    const results = state.weeklyResults.get(weekNum) || [];
    const baselineDataset = computeForAllowance(1);
    const baselineResults = baselineDataset.weeklyResults.get(weekNum) || [];
    const baselineRoundMap = new Map(baselineResults.map(r => [r.memberId, r]));
    const baselineRankMap = new Map(baselineResults.map(r => [r.memberId, r.numericRank]));

    updateWeeklyNavButtons();

    if (elements.weeklySubtitle) {
      const entrantsCount = results.length;
      const sweepCfg = (state.prizesConfig && state.prizesConfig.sweep) ? state.prizesConfig.sweep : DEFAULT_PRIZES_CONFIG.sweep;
      const fee = (sweepCfg && typeof sweepCfg.entryFee === 'number') ? sweepCfg.entryFee : 2.00;
      const pot = (entrantsCount * fee).toFixed(2);
      const pctText = Math.round(allowance * 100);
      const arrowNote = allowance === 1
        ? 'Baseline 100% allowance'
        : `Comparing vs 100% allowance (arrows show position change)`;
      elements.weeklySubtitle.innerHTML = formatInfoTextHtml(
        `Week ${weekNum} • Allowance: ${pctText}% (${allowance}) • ${entrantsCount} Entrants • Sweep Pot: £${pot}\n${arrowNote}`
      );
    }

    let filtered = results;
    if (state.weeklyLeagueFilter === 'league') {
      filtered = filtered.filter(r => r.inLeague);
    } else if (state.weeklyLeagueFilter === 'nonleague') {
      filtered = filtered.filter(r => !r.inLeague);
    }

    const q = state.weeklySearch.trim().toLowerCase();
    if (q) {
      filtered = filtered.filter(r => r.name.toLowerCase().includes(q));
    }

    const mode = state.weeklyScoreMode || 'points';
    if (state.weeklySortCol && state.weeklySortCol !== 'pos') {
      const col = state.weeklySortCol;
      const dir = state.weeklySortDir === 'desc' ? -1 : 1;
      filtered = [...filtered].sort((a, b) => {
        if (col === 'total') {
          let valA = a.stablefordTotal;
          let valB = b.stablefordTotal;
          if (mode === 'gross') {
            const incA = !a.grossScores || a.grossScores.length < 18 || a.grossScores.some(g => !g || g <= 0);
            const incB = !b.grossScores || b.grossScores.length < 18 || b.grossScores.some(g => !g || g <= 0);
            valA = incA ? null : a.grossTotal;
            valB = incB ? null : b.grossTotal;
          } else if (mode === 'nett') {
            const incA = !a.grossScores || a.grossScores.length < 18 || a.grossScores.some(g => !g || g <= 0);
            const incB = !b.grossScores || b.grossScores.length < 18 || b.grossScores.some(g => !g || g <= 0);
            valA = incA ? null : (a.grossTotal - (a.playingHcap || 0));
            valB = incB ? null : (b.grossTotal - (b.playingHcap || 0));
          } else if (mode === 'par3') {
            valA = getPar3PointsTotal(a);
            valB = getPar3PointsTotal(b);
          }
          if (valA === null && valB === null) return (a.numericRank || 99999) - (b.numericRank || 99999);
          if (valA === null) return 1;
          if (valB === null) return -1;
          if (valA !== valB) return (valA - valB) * dir;
          return (a.numericRank || 99999) - (b.numericRank || 99999);
        }
        if (col === 'diff') {
          const dA = getWeeklyPointsDiff(a, baselineRoundMap.get(a.memberId), mode);
          const dB = getWeeklyPointsDiff(b, baselineRoundMap.get(b.memberId), mode);
          if (dA === null && dB === null) return (a.numericRank || 99999) - (b.numericRank || 99999);
          if (dA === null) return 1;
          if (dB === null) return -1;
          if (dA !== dB) return (dA - dB) * dir;
          return (a.numericRank || 99999) - (b.numericRank || 99999);
        }
        return 0;
      });
    } else if (state.weeklySortCol === 'pos' && state.weeklySortDir === 'desc') {
      filtered = [...filtered].reverse();
    }

    document.querySelectorAll('#weekly-table th.sortable-th').forEach(th => {
      const col = th.getAttribute('data-sort');
      const icon = th.querySelector('.sort-icon');
      th.classList.remove('sort-active');
      if (icon) icon.textContent = '';
      if (state.weeklySortCol === col) {
        th.classList.add('sort-active');
        if (icon) icon.textContent = state.weeklySortDir === 'desc' ? ' ▼' : ' ▲';
      }
    });

    elements.weeklyTbody.innerHTML = '';
    if (filtered.length === 0) {
      elements.weeklyTbody.innerHTML = `<tr><td colspan="22" class="empty-state">No scorecards found for this week.</td></tr>`;
      return;
    }

    filtered.forEach(r => {
      const tr = document.createElement('tr');
      tr.className = 'clickable-row';
      tr.title = 'Click to view hole-by-hole scorecard';

      let rankClass = '';
      if (r.numericRank === 1) rankClass = 'rank-top-1';
      else if (r.numericRank === 2) rankClass = 'rank-top-2';
      else if (r.numericRank === 3) rankClass = 'rank-top-3';

      const baseRank = baselineRankMap.get(r.memberId);
      const { html: rankChangeHtml } = buildBaselineRankChip(r.numericRank, baseRank, allowance);

      let holeCellsHtml = '';
      if (mode === 'gross' || mode === 'nett') {
        if (r.grossScores && r.grossScores.length >= 18) {
          for (let h = 0; h < 18; h++) {
            const g = r.grossScores[h];
            const strokes = (r.holeStrokes && r.holeStrokes[h] !== undefined) ? r.holeStrokes[h] : 0;
            const holePar = (state.course && state.course.holes && state.course.holes[h]) ? state.course.holes[h].par : 4;
            const tip = buildHoleTooltip(r, h);
            const val = mode === 'nett' ? (g && g > 0 ? g - strokes : 0) : g;
            holeCellsHtml += `<td class="text-center hole-col" title="${escapeHtml(tip)}">${renderGrossScoreChip(val, holePar)}</td>`;
          }
        } else {
          for (let h = 0; h < 18; h++) {
            holeCellsHtml += `<td class="text-center hole-col" style="color: var(--text-light);">-</td>`;
          }
        }
      } else {
        const dimNonPar3 = mode === 'par3';
        if (r.holePoints && r.holePoints.length >= 18) {
          for (let h = 0; h < 18; h++) {
            const pt = r.holePoints[h] !== undefined ? r.holePoints[h] : '-';
            const tip = buildHoleTooltip(r, h);
            const dimClass = (dimNonPar3 && !isPar3Hole(h)) ? ' hole-dimmed' : '';
            holeCellsHtml += `<td class="text-center hole-col${dimClass}" title="${escapeHtml(tip)}">${renderPointChip(pt)}</td>`;
          }
        } else {
          for (let h = 0; h < 18; h++) {
            const dimClass = (dimNonPar3 && !isPar3Hole(h)) ? ' hole-dimmed' : '';
            holeCellsHtml += `<td class="text-center hole-col${dimClass}" style="color: var(--text-light);">-</td>`;
          }
        }
      }

      let totalCellDisplay = r.stablefordTotal;
      if (mode === 'gross') {
        const hasInc = !r.grossScores || r.grossScores.length < 18 || r.grossScores.some(g => !g || g <= 0);
        totalCellDisplay = hasInc ? 'NR' : r.grossTotal;
      } else if (mode === 'nett') {
        const hasInc = !r.grossScores || r.grossScores.length < 18 || r.grossScores.some(g => !g || g <= 0);
        totalCellDisplay = hasInc ? 'NR' : (r.grossTotal - (r.playingHcap || 0));
      } else if (mode === 'par3') {
        const p3 = getPar3PointsTotal(r);
        totalCellDisplay = p3 !== null ? p3 : '-';
      }

      const ptsDiff = getWeeklyPointsDiff(r, baselineRoundMap.get(r.memberId), mode);
      const ptsDiffHtml = formatPointsDiffHtml(ptsDiff, allowance);

      tr.innerHTML = `
        <td class="text-center"><span class="rank-badge ${rankClass}">${r.pos}</span></td>
        <td class="sticky-col-name player-name-cell">${escapeHtml(r.name)} <span class="player-hci">${formatPlayerHci(r.enteringHCI, r.playingHcap)}</span>${rankChangeHtml}</td>
        ${holeCellsHtml}
        <td class="text-center total-score-cell">${totalCellDisplay}</td>
        <td class="text-center diff-col">${ptsDiffHtml}</td>
      `;

      tr.addEventListener('click', () => toggleAccordion(tr, r));
      elements.weeklyTbody.appendChild(tr);
    });
  }

  function toggleAccordion(rowEl, round) {
    const existing = rowEl.nextElementSibling;
    if (existing && existing.classList.contains('drawer-row')) {
      existing.remove();
      rowEl.classList.remove('row-expanded');
      return;
    }

    const parent = rowEl.parentElement;
    if (parent) {
      parent.querySelectorAll('.drawer-row').forEach(d => d.remove());
      parent.querySelectorAll('.row-expanded').forEach(r => r.classList.remove('row-expanded'));
    }

    rowEl.classList.add('row-expanded');

    const allowance = getCurrentAllowance();
    const { combinedCut } = getWeeklyCutDetails(round);
    const newHci = round1(round.enteringHCI + combinedCut);
    const cutBadgeCls = combinedCut < 0 ? 'cut-badge-red' : (combinedCut > 0 ? 'cut-badge-amber' : 'cut-badge-neutral');
    const cutText = combinedCut > 0 ? `+${combinedCut.toFixed(1)}` : combinedCut.toFixed(1);

    let outPar = 0, outGross = 0, outNett = 0, outPts = 0, outHasNr = false;
    let inPar = 0, inGross = 0, inNett = 0, inPts = 0, inHasNr = false;
    let rowsHtml = '';

    for (let h = 0; h < 18; h++) {
      const hole = state.course.holes[h];
      const g = (round.grossScores && round.grossScores[h]) || 0;
      const st = (round.holeStrokes && round.holeStrokes[h]) || 0;
      const pt = (round.holePoints && round.holePoints[h]) || 0;
      const nett = g > 0 ? g - st : 0;

      if (h < 9) {
        outPar += hole.par;
        outPts += pt;
        if (g > 0) { outGross += g; outNett += nett; } else { outHasNr = true; }
      } else {
        inPar += hole.par;
        inPts += pt;
        if (g > 0) { inGross += g; inNett += nett; } else { inHasNr = true; }
      }

      const twoCls = g === 2 ? ' gross-two-highlight' : '';
      rowsHtml += `
        <tr class="${twoCls}">
          <td><strong>${hole.hole}</strong> ${escapeHtml(hole.name || '')}</td>
          <td class="text-center">${hole.par}</td>
          <td class="text-center">${hole.si}</td>
          <td class="text-center">${st}</td>
          <td class="text-center">${g > 0 ? g : 'NR'}</td>
          <td class="text-center">${g > 0 ? nett : 'NR'}</td>
          <td class="text-center">${renderPointChip(pt)}</td>
        </tr>
      `;

      if (h === 8) {
        rowsHtml += `
          <tr class="scorecard-subtotal-row">
            <td><strong>OUT (1–9)</strong></td>
            <td class="text-center"><strong>${outPar}</strong></td>
            <td class="text-center">-</td>
            <td class="text-center">-</td>
            <td class="text-center"><strong>${outHasNr ? 'NR' : outGross}</strong></td>
            <td class="text-center"><strong>${outHasNr ? 'NR' : outNett}</strong></td>
            <td class="text-center"><strong>${outPts}</strong></td>
          </tr>
        `;
      }
    }

    const totalHasNr = outHasNr || inHasNr;
    rowsHtml += `
      <tr class="scorecard-subtotal-row">
        <td><strong>IN (10–18)</strong></td>
        <td class="text-center"><strong>${inPar}</strong></td>
        <td class="text-center">-</td>
        <td class="text-center">-</td>
        <td class="text-center"><strong>${inHasNr ? 'NR' : inGross}</strong></td>
        <td class="text-center"><strong>${inHasNr ? 'NR' : inNett}</strong></td>
        <td class="text-center"><strong>${inPts}</strong></td>
      </tr>
      <tr class="scorecard-total-row">
        <td><strong>TOTAL</strong></td>
        <td class="text-center"><strong>${outPar + inPar}</strong></td>
        <td class="text-center">-</td>
        <td class="text-center"><strong>${round.playingHcap}</strong></td>
        <td class="text-center"><strong>${totalHasNr ? 'NR' : (outGross + inGross)}</strong></td>
        <td class="text-center"><strong>${totalHasNr ? 'NR' : (outNett + inNett)}</strong></td>
        <td class="text-center"><strong>${outPts + inPts}</strong></td>
      </tr>
    `;

    const drawerTr = document.createElement('tr');
    drawerTr.className = 'drawer-row';
    drawerTr.innerHTML = `
      <td colspan="22">
        <div class="scorecard-drawer">
          <div class="drawer-header-badges">
            <span class="drawer-badge">Current HCI: <strong>${round.enteringHCI.toFixed(1)}</strong></span>
            <span class="drawer-badge">Allowance: <strong>${Math.round(allowance * 100)}%</strong> (Playing Hcap: <strong>${round.playingHcap}</strong>)</span>
            <span class="drawer-badge ${cutBadgeCls}">Cut: <strong>${cutText}</strong></span>
            <span class="drawer-badge">New HCI: <strong>${newHci.toFixed(1)}</strong></span>
            ${round.day ? `<span class="drawer-badge">${escapeHtml(round.day)}</span>` : ''}
          </div>
          <div class="table-responsive">
            <table class="scorecard-detail-table">
              <thead>
                <tr>
                  <th>Hole</th>
                  <th class="text-center">Par</th>
                  <th class="text-center">SI</th>
                  <th class="text-center">Strokes</th>
                  <th class="text-center">Gross</th>
                  <th class="text-center">Nett</th>
                  <th class="text-center">Points</th>
                </tr>
              </thead>
              <tbody>${rowsHtml}</tbody>
            </table>
          </div>
        </div>
      </td>
    `;
    rowEl.after(drawerTr);
  }

  // =========================================================================
  // TAB 2: WINTER LEAGUE LEADERBOARD RENDERING & DRAWER
  // =========================================================================

  function populateLeaderboardWeekSelector() {
    if (!elements.leaderboardWeekSelect) return;
    elements.leaderboardWeekSelect.innerHTML = '';
    if (state.weeksData.length === 0) {
      const opt = document.createElement('option');
      opt.value = 0;
      opt.textContent = 'No weeks recorded';
      elements.leaderboardWeekSelect.appendChild(opt);
      return;
    }
    const currentWeek = state.leaderboardWeek || state.latestWeek;
    state.weeksData.forEach(w => {
      const opt = document.createElement('option');
      opt.value = w.weekNum;
      opt.textContent = `Week ${w.weekNum}`;
      if (w.weekNum === currentWeek) opt.selected = true;
      elements.leaderboardWeekSelect.appendChild(opt);
    });
    updateLeaderboardNavButtons();
  }

  function updateLeaderboardNavButtons() {
    const currentWeek = state.leaderboardWeek || state.latestWeek;
    if (elements.btnLeaderboardPrev) elements.btnLeaderboardPrev.disabled = currentWeek <= 1;
    if (elements.btnLeaderboardNext) elements.btnLeaderboardNext.disabled = currentWeek >= state.latestWeek;
    if (elements.leaderboardWeekSelect && elements.leaderboardWeekSelect.value !== String(currentWeek)) {
      elements.leaderboardWeekSelect.value = String(currentWeek);
    }
  }

  function updateLeaderboardScoreModeUI() {
    const chk = elements.leaderboardScoreMode;
    const txt = document.getElementById('leaderboard-score-mode-text');
    if (!chk) return;
    const mode = state.leaderboardScoreMode || 'points';
    if (mode === 'gross') {
      chk.checked = true;
      chk.indeterminate = false;
      if (txt) txt.textContent = '🏌️ Gross';
    } else if (mode === 'nett') {
      chk.checked = false;
      chk.indeterminate = true;
      if (txt) txt.textContent = '📉 Nett';
    } else if (mode === 'par3') {
      chk.checked = true;
      chk.indeterminate = true;
      if (txt) txt.textContent = '🎯 Par 3';
    } else {
      chk.checked = false;
      chk.indeterminate = false;
      if (txt) txt.textContent = '⭐ Stableford';
    }
  }

  function renderLeaderboardTable() {
    const asOfWeek = state.leaderboardWeek || state.latestWeek;
    const allowance = getCurrentAllowance();

    const prepared = getPreparedLeaderboard(asOfWeek, allowance);
    const baselinePrepared = getPreparedLeaderboard(asOfWeek, 1);
    const baselinePlayerMap = new Map(baselinePrepared.map(p => [p.memberId, p]));
    const baselineRankMap = new Map(baselinePrepared.map(p => [p.memberId, p.numericRank]));

    updateLeaderboardNavButtons();

    if (elements.leaderboardSubtitle) {
      const pctText = Math.round(allowance * 100);
      const arrowNote = allowance === 1
        ? 'Baseline 100% allowance • Handicaps shown are new handicaps for next week'
        : `Comparing vs 100% allowance (arrows show position change) • Handicaps shown are new handicaps for next week`;
      elements.leaderboardSubtitle.innerHTML = formatInfoTextHtml(
        `Winter League • Week ${asOfWeek} • Allowance: ${pctText}% (${allowance}) • Best 10 Stableford Scores Count\n${arrowNote}`
      );
    }

    const q = state.leaderboardSearch.trim().toLowerCase();
    let filtered = q ? prepared.filter(p => p.name.toLowerCase().includes(q)) : prepared;

    const mode = state.leaderboardScoreMode || 'points';
    if (state.leaderboardSortCol !== 'pos' || state.leaderboardSortDir !== 'asc') {
      const col = state.leaderboardSortCol;
      const isDesc = state.leaderboardSortDir === 'desc';
      filtered = [...filtered].sort((a, b) => {
        if (col === 'pos') {
          if (a.numericRank !== b.numericRank) {
            return isDesc ? (b.numericRank - a.numericRank) : (a.numericRank - b.numericRank);
          }
          return a.name.localeCompare(b.name);
        }
        let diff = 0;
        if (col === 'total') {
          const aT = a._modeMetrics.total;
          const bT = b._modeMetrics.total;
          if (aT === null && bT === null) return a.numericRank - b.numericRank;
          if (aT === null) return 1;
          if (bT === null) return -1;
          diff = isDesc ? (bT - aT) : (aT - bT);
        } else if (col === 'round') {
          diff = isDesc ? (b._modeMetrics.roundsCount - a._modeMetrics.roundsCount) : (a._modeMetrics.roundsCount - b._modeMetrics.roundsCount);
        } else if (col === 'diff') {
          const baseA = baselinePlayerMap.get(a.memberId);
          const baseB = baselinePlayerMap.get(b.memberId);
          const dA = (a._modeMetrics.total !== null && baseA && baseA._modeMetrics.total !== null)
            ? (a._modeMetrics.total - baseA._modeMetrics.total)
            : null;
          const dB = (b._modeMetrics.total !== null && baseB && baseB._modeMetrics.total !== null)
            ? (b._modeMetrics.total - baseB._modeMetrics.total)
            : null;
          if (dA === null && dB === null) return a.numericRank - b.numericRank;
          if (dA === null) return 1;
          if (dB === null) return -1;
          diff = isDesc ? (dB - dA) : (dA - dB);
        } else if (col === 'avg') {
          const aAvg = a._modeMetrics.avgScore === '-' ? -9999 : parseFloat(a._modeMetrics.avgScore);
          const bAvg = b._modeMetrics.avgScore === '-' ? -9999 : parseFloat(b._modeMetrics.avgScore);
          diff = isDesc ? (bAvg - aAvg) : (aAvg - bAvg);
        } else if (col === 'money') {
          diff = isDesc ? ((b.totalMoneyWon || 0) - (a.totalMoneyWon || 0)) : ((a.totalMoneyWon || 0) - (b.totalMoneyWon || 0));
        }
        if (diff !== 0) return diff;
        return a.numericRank - b.numericRank;
      });
    }

    document.querySelectorAll('#leaderboard-table th.sortable-th').forEach(th => {
      const col = th.getAttribute('data-sort');
      const icon = th.querySelector('.sort-icon');
      if (state.leaderboardSortCol === col) {
        th.classList.add('sort-active');
        if (icon) icon.textContent = state.leaderboardSortDir === 'desc' ? ' ▼' : ' ▲';
      } else {
        th.classList.remove('sort-active');
        if (icon) icon.textContent = '';
      }
    });

    const maxSeasonWeeks = (state.fixturesConfig && (state.fixturesConfig.totalWeeks || (state.fixturesConfig.fixtures && state.fixturesConfig.fixtures.length))) || 20;
    const isLastWeek = asOfWeek >= maxSeasonWeeks;

    elements.leaderboardTbody.innerHTML = '';
    if (filtered.length === 0) {
      elements.leaderboardTbody.innerHTML = `<tr><td colspan="17" class="empty-state">No matching league participants found.</td></tr>`;
      return;
    }

    filtered.forEach(p => {
      const tr = document.createElement('tr');

      let rankClass = '';
      if (isLastWeek) {
        if (p.numericRank === 1) rankClass = 'rank-top-1';
        else if (p.numericRank === 2) rankClass = 'rank-top-2';
        else if (p.numericRank === 3) rankClass = 'rank-top-3';
      }

      const baseRank = baselineRankMap.get(p.memberId);
      const { html: rankChangeHtml, titleSuffix } = buildBaselineRankChip(p.numericRank, baseRank, allowance);
      const rankTitle = `Position: ${p.pos}${titleSuffix}`;

      const basePlayer = baselinePlayerMap.get(p.memberId);
      const m = p._modeMetrics;
      const ptsDiff = (m.total !== null && basePlayer && basePlayer._modeMetrics.total !== null)
        ? (m.total - basePlayer._modeMetrics.total)
        : null;
      const ptsDiffHtml = formatPointsDiffHtml(ptsDiff, allowance);

      const unitLabel = mode === 'points' ? 'pts' : (mode === 'par3' ? 'Par 3 pts' : (mode === 'gross' ? 'gross' : 'nett'));

      let scoresHtml = '';
      for (let k = 0; k < 10; k++) {
        const s = m.best10[k];
        if (s !== undefined) {
          const hmClass = getLeaderboardChipHeatmapClass(s.points, mode);
          scoresHtml += `<td class="text-center score-col"><span class="score-chip ${hmClass}" title="Week ${s.weekNum}: ${s.points} ${unitLabel}">${s.points}</span></td>`;
        } else {
          scoresHtml += `<td class="text-center score-col"><span class="score-chip score-empty">-</span></td>`;
        }
      }

      const avgTip = m.roundsCount > 0
        ? `Season Average (${unitLabel}): ${m.avgScore} (${m.allSum} total / ${m.roundsCount} round${m.roundsCount > 1 ? 's' : ''}) • Best 10 Avg: ${m.countingAvg}`
        : 'No qualifying rounds played';

      const moneyTip = p.totalMoneyWon > 0
        ? `Combined Winnings: £${p.totalMoneyWon.toFixed(2)} (Weekend Sweep: £${p.sweepMoney.toFixed(2)} • Magic 2s: £${p.magic2sMoney.toFixed(2)})`
        : 'No prize winnings';

      const avgDisplay = m.avgScore !== '-'
        ? `<strong style="font-variant-numeric: tabular-nums;">${m.avgScore}</strong>`
        : `<span style="color: var(--text-light);">-</span>`;

      const moneyDisplay = p.totalMoneyWon > 0
        ? `<strong style="color: #166534; font-variant-numeric: tabular-nums;">£${p.totalMoneyWon.toFixed(2)}</strong>`
        : `<span style="color: var(--text-light);">-</span>`;

      tr.className = 'clickable-row';
      tr.title = `${rankTitle} • Click to view rounds record`;
      tr.innerHTML = `
        <td class="text-center"><span class="rank-badge ${rankClass}" title="${escapeHtml(rankTitle)}">${p.pos}</span></td>
        <td class="sticky-col-name player-name-cell">${escapeHtml(p.name)} <span class="player-hci">${formatPlayerHci(p.currentHCI, p.playingStrokes)}</span>${rankChangeHtml}</td>
        <td class="text-center rounds-col">${p.rounds}</td>
        <td class="text-center avg-col col-desktop-only" title="${escapeHtml(avgTip)}">${avgDisplay}</td>
        <td class="text-center money-col col-desktop-only" title="${escapeHtml(moneyTip)}">${moneyDisplay}</td>
        <td class="text-center total-score-cell">${m.total !== null ? m.total : '-'}</td>
        <td class="text-center diff-col">${ptsDiffHtml}</td>
        ${scoresHtml}
      `;

      tr.addEventListener('click', () => toggleLeaderboardAccordion(tr, p));
      elements.leaderboardTbody.appendChild(tr);
    });
  }

  function toggleLeaderboardAccordion(rowEl, player) {
    const existing = rowEl.nextElementSibling;
    if (existing && existing.classList.contains('drawer-row')) {
      existing.remove();
      rowEl.classList.remove('row-expanded');
      return;
    }

    const parent = rowEl.parentElement;
    if (parent) {
      parent.querySelectorAll('.drawer-row').forEach(d => d.remove());
      parent.querySelectorAll('.row-expanded').forEach(r => r.classList.remove('row-expanded'));
    }

    rowEl.classList.add('row-expanded');

    const asOfWeek = state.leaderboardWeek || state.latestWeek;
    const countingWeeks = new Set(player.best10.map(b => b.weekNum));
    const rounds = [];
    player.weeklyRounds.forEach((r, wNum) => {
      if (wNum <= asOfWeek) rounds.push(r);
    });
    rounds.sort((a, b) => a.weekNum - b.weekNum);

    let rowsHtml = '';
    if (rounds.length === 0) {
      rowsHtml = `<tr><td colspan="7" class="text-center" style="color: var(--text-light);">No rounds played up to Week ${asOfWeek}.</td></tr>`;
    } else {
      rounds.forEach(r => {
        const isCounting = countingWeeks.has(r.weekNum);
        const { combinedCut } = getWeeklyCutDetails(r);
        const cutStr = combinedCut > 0 ? `+${combinedCut.toFixed(1)}` : combinedCut.toFixed(1);
        const cutCls = combinedCut < 0 ? 'cut-val' : (combinedCut > 0 ? 'increase-val' : 'no-cut');
        const prizeTotal = Math.round(((r.prizeMoney || 0) + (r.magic2sPrize || 0)) * 100) / 100;
        rowsHtml += `
          <tr>
            <td><strong>Week ${r.weekNum}</strong>${isCounting ? ' <span class="badge-counting">★ Counting</span>' : ''}</td>
            <td class="text-center">${r.enteringHCI.toFixed(1)} (${r.playingHcap})</td>
            <td class="text-center">${r.pos}</td>
            <td class="text-center"><strong>${r.stablefordTotal}</strong></td>
            <td class="text-center"><span class="${cutCls}">${cutStr}</span></td>
            <td class="text-center">${prizeTotal > 0 ? `£${prizeTotal.toFixed(2)}` : '-'}</td>
          </tr>
        `;
      });
    }

    const drawerTr = document.createElement('tr');
    drawerTr.className = 'drawer-row';
    drawerTr.innerHTML = `
      <td colspan="17">
        <div class="scorecard-drawer">
          <div class="drawer-header-badges">
            <span class="drawer-badge">Starting HCI: <strong>${player.origHCI.toFixed(1)}</strong></span>
            <span class="drawer-badge">Current HCI: <strong>${player.currentHCI.toFixed(1)}</strong></span>
            <span class="drawer-badge">Allowance: <strong>${Math.round(getCurrentAllowance() * 100)}%</strong> (Next Playing Hcap: <strong>${player.playingStrokes}</strong>)</span>
            <span class="drawer-badge">Best 10 Total: <strong>${player.totalScore !== null ? player.totalScore : '-'}</strong></span>
          </div>
          <div class="table-responsive">
            <table class="scorecard-detail-table">
              <thead>
                <tr>
                  <th>Week</th>
                  <th class="text-center">HCI (Strokes)</th>
                  <th class="text-center">Pos</th>
                  <th class="text-center">Points</th>
                  <th class="text-center">Cut</th>
                  <th class="text-center">Prize</th>
                </tr>
              </thead>
              <tbody>${rowsHtml}</tbody>
            </table>
          </div>
        </div>
      </td>
    `;
    rowEl.after(drawerTr);
  }

  // =========================================================================
  // TAB SWITCHING & DATA LOADING
  // =========================================================================

  function switchTab(tabId) {
    document.querySelectorAll('.tab-btn').forEach(btn => {
      btn.classList.toggle('active', btn.getAttribute('data-tab') === tabId);
    });
    document.querySelectorAll('.view-panel').forEach(panel => {
      panel.classList.toggle('active', panel.id === tabId);
    });
    if (elements.mobileTabSelect && elements.mobileTabSelect.value !== tabId) {
      elements.mobileTabSelect.value = tabId;
    }
  }

  async function discoverAndLoadData() {
    const isFileProtocol = window.location.protocol === 'file:';

    if (isFileProtocol && window.GOLF_DATA) {
      if (elements.localProtocolBanner) elements.localProtocolBanner.style.display = 'flex';
      state.course = window.GOLF_DATA.course || {};
      state.cutsConfig = window.GOLF_DATA.cuts || {};
      state.prizesConfig = window.GOLF_DATA.prizes || DEFAULT_PRIZES_CONFIG;
      state.magic2sConfig = window.GOLF_DATA.magic2s || { draws: [] };
      state.tabsConfig = window.GOLF_DATA.tabs || {};
      state.fixturesConfig = window.GOLF_DATA.fixtures || {};
      state.members = window.GOLF_DATA.members || [];
      state.weeksData = (window.GOLF_DATA.weeks || []).sort((a, b) => a.weekNum - b.weekNum);
      state.latestWeek = state.weeksData.length > 0 ? state.weeksData[state.weeksData.length - 1].weekNum : 0;
      return;
    }

    const ts = Date.now();
    const fetchOpts = { cache: 'no-store' };

    const [courseRes, cutsRes, prizesRes, magic2sRes, tabsRes, fixturesRes, membersRes] = await Promise.all([
      fetch(`../config/course.json?v=${ts}`, fetchOpts),
      fetch(`../config/cuts.json?v=${ts}`, fetchOpts),
      fetch(`../config/prizes.json?v=${ts}`, fetchOpts),
      fetch(`../config/magic2s.json?v=${ts}`, fetchOpts),
      fetch(`../config/tabs.json?v=${ts}`, fetchOpts),
      fetch(`../config/fixtures.json?v=${ts}`, fetchOpts),
      fetch(`../data/members.json?v=${ts}`, fetchOpts)
    ]);

    if (!courseRes.ok || !membersRes.ok) {
      throw new Error('Failed to load required course or members configuration from ../config/ and ../data/.');
    }

    state.course = await courseRes.json();
    state.cutsConfig = cutsRes.ok ? await cutsRes.json() : {};
    state.prizesConfig = prizesRes.ok ? await prizesRes.json() : DEFAULT_PRIZES_CONFIG;
    state.magic2sConfig = magic2sRes.ok ? await magic2sRes.json() : { draws: [] };
    state.tabsConfig = tabsRes.ok ? await tabsRes.json() : {};
    state.fixturesConfig = fixturesRes.ok ? await fixturesRes.json() : {};
    state.members = await membersRes.json();

    const weeks = [];
    for (let w = 1; w <= 20; w++) {
      const weekStr = String(w).padStart(2, '0');
      try {
        const res = await fetch(`../data/${weekStr}.json?v=${ts}`, fetchOpts);
        if (!res.ok) break;
        const json = await res.json();
        weeks.push({ weekNum: w, rounds: Array.isArray(json) ? json : (json.rounds || []) });
      } catch (e) {
        break;
      }
    }

    state.weeksData = weeks;
    state.latestWeek = weeks.length > 0 ? weeks[weeks.length - 1].weekNum : 0;
  }

  function bindElements() {
    elements.localProtocolBanner = document.getElementById('local-protocol-banner');
    elements.localNoticeClose = document.getElementById('local-notice-close');
    elements.loadingState = document.getElementById('loading-state');
    elements.errorState = document.getElementById('error-state');
    elements.errorMessage = document.getElementById('error-message');
    elements.metaPar = document.getElementById('meta-par');
    elements.metaAllowance = document.getElementById('meta-allowance');
    elements.metaLatestWeek = document.getElementById('meta-latest-week');
    elements.mobileTabSelect = document.getElementById('mobile-tab-select');

    // Weekly Stableford elements
    elements.weeklySubtitle = document.getElementById('weekly-subtitle');
    elements.weeklyHideNonLeague = document.getElementById('weekly-hide-non-league');
    elements.weeklyShowGross = document.getElementById('weekly-show-gross');
    elements.weekSelect = document.getElementById('week-select');
    elements.btnWeeklyPrev = document.getElementById('btn-weekly-prev');
    elements.btnWeeklyNext = document.getElementById('btn-weekly-next');
    elements.weeklySearch = document.getElementById('weekly-search');
    elements.weeklyTbody = document.getElementById('weekly-tbody');
    elements.weeklyAllowanceGroup = document.getElementById('weekly-allowance-group');
    elements.weeklyAllowanceLabel = document.getElementById('weekly-allowance-label');
    elements.btnWeeklyAllowancePrev = document.getElementById('btn-weekly-allowance-prev');
    elements.btnWeeklyAllowanceNext = document.getElementById('btn-weekly-allowance-next');

    // Leaderboard elements
    elements.leaderboardSubtitle = document.getElementById('leaderboard-subtitle');
    elements.leaderboardScoreMode = document.getElementById('leaderboard-score-mode');
    elements.leaderboardWeekSelect = document.getElementById('leaderboard-week-select');
    elements.btnLeaderboardPrev = document.getElementById('btn-leaderboard-prev');
    elements.btnLeaderboardNext = document.getElementById('btn-leaderboard-next');
    elements.leaderboardSearch = document.getElementById('leaderboard-search');
    elements.leaderboardTbody = document.getElementById('leaderboard-tbody');
    elements.leaderboardAllowanceGroup = document.getElementById('leaderboard-allowance-group');
    elements.leaderboardAllowanceLabel = document.getElementById('leaderboard-allowance-label');
    elements.btnLeaderboardAllowancePrev = document.getElementById('btn-leaderboard-allowance-prev');
    elements.btnLeaderboardAllowanceNext = document.getElementById('btn-leaderboard-allowance-next');
  }

  function bindEvents() {
    if (elements.localNoticeClose) {
      elements.localNoticeClose.addEventListener('click', () => {
        if (elements.localProtocolBanner) elements.localProtocolBanner.style.display = 'none';
      });
    }

    document.querySelectorAll('.tab-btn').forEach(btn => {
      btn.addEventListener('click', () => switchTab(btn.getAttribute('data-tab')));
    });

    if (elements.mobileTabSelect) {
      elements.mobileTabSelect.addEventListener('change', e => switchTab(e.target.value));
    }

    // Allowance navigation (synchronized across both tabs)
    if (elements.btnWeeklyAllowancePrev) elements.btnWeeklyAllowancePrev.addEventListener('click', () => stepAllowance(-1));
    if (elements.btnWeeklyAllowanceNext) elements.btnWeeklyAllowanceNext.addEventListener('click', () => stepAllowance(1));
    if (elements.btnLeaderboardAllowancePrev) elements.btnLeaderboardAllowancePrev.addEventListener('click', () => stepAllowance(-1));
    if (elements.btnLeaderboardAllowanceNext) elements.btnLeaderboardAllowanceNext.addEventListener('click', () => stepAllowance(1));

    // Weekly week nav
    if (elements.weekSelect) {
      elements.weekSelect.addEventListener('change', e => {
        state.selectedWeek = parseInt(e.target.value, 10) || state.latestWeek;
        renderWeeklyTable();
      });
    }
    if (elements.btnWeeklyPrev) {
      elements.btnWeeklyPrev.addEventListener('click', () => {
        if (state.selectedWeek > 1) {
          state.selectedWeek--;
          renderWeeklyTable();
        }
      });
    }
    if (elements.btnWeeklyNext) {
      elements.btnWeeklyNext.addEventListener('click', () => {
        if (state.selectedWeek < state.latestWeek) {
          state.selectedWeek++;
          renderWeeklyTable();
        }
      });
    }

    // Weekly filters & search
    if (elements.weeklyHideNonLeague) {
      elements.weeklyHideNonLeague.addEventListener('click', e => {
        e.preventDefault();
        if (state.weeklyLeagueFilter === 'all') state.weeklyLeagueFilter = 'league';
        else if (state.weeklyLeagueFilter === 'league') state.weeklyLeagueFilter = 'nonleague';
        else state.weeklyLeagueFilter = 'all';
        updateWeeklyLeagueFilterUI();
        renderWeeklyTable();
      });
    }
    if (elements.weeklyShowGross) {
      elements.weeklyShowGross.addEventListener('click', e => {
        e.preventDefault();
        if (state.weeklyScoreMode === 'points') state.weeklyScoreMode = 'gross';
        else if (state.weeklyScoreMode === 'gross') state.weeklyScoreMode = 'nett';
        else if (state.weeklyScoreMode === 'nett') state.weeklyScoreMode = 'par3';
        else state.weeklyScoreMode = 'points';
        updateWeeklyScoreModeUI();
        renderWeeklyTable();
      });
    }
    if (elements.weeklySearch) {
      elements.weeklySearch.addEventListener('input', e => {
        state.weeklySearch = e.target.value;
        renderWeeklyTable();
      });
    }

    document.querySelectorAll('#weekly-table th.sortable-th').forEach(th => {
      th.addEventListener('click', () => {
        const col = th.getAttribute('data-sort');
        if (state.weeklySortCol === col) {
          state.weeklySortDir = state.weeklySortDir === 'asc' ? 'desc' : 'asc';
        } else {
          state.weeklySortCol = col;
          state.weeklySortDir = col === 'pos' ? 'asc' : 'desc';
        }
        renderWeeklyTable();
      });
    });

    // Leaderboard week nav
    if (elements.leaderboardWeekSelect) {
      elements.leaderboardWeekSelect.addEventListener('change', e => {
        state.leaderboardWeek = parseInt(e.target.value, 10) || state.latestWeek;
        renderLeaderboardTable();
      });
    }
    if (elements.btnLeaderboardPrev) {
      elements.btnLeaderboardPrev.addEventListener('click', () => {
        if (state.leaderboardWeek > 1) {
          state.leaderboardWeek--;
          renderLeaderboardTable();
        }
      });
    }
    if (elements.btnLeaderboardNext) {
      elements.btnLeaderboardNext.addEventListener('click', () => {
        if (state.leaderboardWeek < state.latestWeek) {
          state.leaderboardWeek++;
          renderLeaderboardTable();
        }
      });
    }

    // Leaderboard score mode & search
    if (elements.leaderboardScoreMode) {
      elements.leaderboardScoreMode.addEventListener('click', e => {
        e.preventDefault();
        if (state.leaderboardScoreMode === 'points') state.leaderboardScoreMode = 'gross';
        else if (state.leaderboardScoreMode === 'gross') state.leaderboardScoreMode = 'nett';
        else if (state.leaderboardScoreMode === 'nett') state.leaderboardScoreMode = 'par3';
        else state.leaderboardScoreMode = 'points';
        updateLeaderboardScoreModeUI();
        renderLeaderboardTable();
      });
    }
    if (elements.leaderboardSearch) {
      elements.leaderboardSearch.addEventListener('input', e => {
        state.leaderboardSearch = e.target.value;
        renderLeaderboardTable();
      });
    }

    document.querySelectorAll('#leaderboard-table th.sortable-th').forEach(th => {
      th.addEventListener('click', () => {
        const col = th.getAttribute('data-sort');
        if (state.leaderboardSortCol === col) {
          state.leaderboardSortDir = state.leaderboardSortDir === 'asc' ? 'desc' : 'asc';
        } else {
          state.leaderboardSortCol = col;
          state.leaderboardSortDir = (col === 'pos' || col === 'cut') ? 'asc' : 'desc';
        }
        renderLeaderboardTable();
      });
    });
  }

  async function init() {
    bindElements();
    bindEvents();

    try {
      await discoverAndLoadData();

      // Precompute baseline (1.0) and all allowance levels
      ALLOWANCES.forEach(a => computeForAllowance(a));
      activateAllowance(getCurrentAllowance());

      state.selectedWeek = state.latestWeek;
      state.leaderboardWeek = state.latestWeek;

      if (elements.metaPar && state.course) elements.metaPar.textContent = state.course.par || 67;
      if (elements.metaLatestWeek) elements.metaLatestWeek.textContent = `Week ${state.latestWeek}`;

      populateWeekSelector();
      populateLeaderboardWeekSelector();
      updateWeeklyLeagueFilterUI();
      updateWeeklyScoreModeUI();
      updateLeaderboardScoreModeUI();
      updateAllowanceControlsUI();

      renderWeeklyTable();
      renderLeaderboardTable();

      if (elements.loadingState) elements.loadingState.style.display = 'none';
    } catch (err) {
      console.error('Allowances app initialization failed:', err);
      if (elements.loadingState) elements.loadingState.style.display = 'none';
      if (elements.errorState) elements.errorState.style.display = 'block';
      if (elements.errorMessage) elements.errorMessage.textContent = err.message || 'Unable to load competition data.';
    }
  }

  document.addEventListener('DOMContentLoaded', init);
})();

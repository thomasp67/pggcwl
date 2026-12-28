/**
 * ============================================================================
 * Port Glasgow Golf Club - Winter League & Competitions System
 * Client-Side Calculation Engine, Dynamic Discovery & Responsive UI Controller
 * ============================================================================
 * 
 * ARCHITECTURE OVERVIEW:
 * 1. Single Page Application (SPA) architecture operating purely client-side without
 *    any mandatory backend runtime (runs identically from static Apache or file://).
 * 2. Pre-bundled data model loaded from `data/data.js` (with live JSON fetch fallback
 *    when served over HTTP/HTTPS from a local or remote web server).
 * 3. Seven (7) distinct competition & analytics engines:
 *    - Tab 1: Weekend Stableford (Weekly Sweep, Stableford/Gross toggle, 3-way league filter)
 *    - Tab 2: Winter League (Season-long championship, Best 10 counting scores, countback tiebreaks)
 *    - Tab 3: Magic 2's (Weekly Par 3 draw, £1/entry pot, rollovers, non-qualifying 2 detection)
 *    - Tab 4: Last Man Standing (Hole-by-hole sudden death knockout, lives, survivorship tracking)
 *    - Tab 5: Eclectic (Best 18-hole score across rounds, Nett vs Stableford modes, countbacks)
 *    - Tab 6: Bingo (Gross Pars & Net Birdies 18-hole card completion race)
 * 4. Handicap Adjustment Subsystem:
 *    - Exact WHS playing handicap stroke allocation per hole via Course Rating, Slope, & SI
 *    - Tiered handicap cut calculations with buffer caps and 0.1 increases
 *    - Persistent visual distinction: applied cuts prominently highlighted in red
 * ============================================================================
 */

(function () {
  'use strict';

  /**
   * Application Global State
   * Centralized reactive repository for all loaded data, configurations,
   * active tab selections, sorting states, and competition engine results.
   */
  const state = {
    course: null,                 // Course definition: par, slopeRating, courseRating, allowance, holes
    cutsConfig: null,             // Handicap cut rules: triggerPoints, bufferCap, tiers, increase
    members: [],                  // Club membership registry: memberId, name, origHCI, inLeague
    weeksData: [],                // Chronological weekly rounds: Array of { weekNum, weekStr, rounds }
    latestWeek: 0,                // Highest week index currently played and verified
    processedMembers: new Map(),  // memberId -> calculated member state (league scores, cuts, averages)
    weeklyResults: new Map(),     // weekNum -> Array of evaluated round results for that week
    lastmanConfig: {              // Last Man Standing runtime rules (synced with config/lastman.json)
      pointsToSurvive: 2,
      initialLives: 3,
      eligibility: 'league',
      holeOrder: 'si_desc',
      hideUnplayedEliminations: false,
      hideCompetitionSettings: false,
      hideBanner: false
    },
    weeklyLeagueFilter: 'all',    // Tri-state sweep filter: 'all' -> 'league' -> 'non-league'
    weeklyScoreMode: 'points',    // Score display mode: 'points' -> 'gross' -> 'nett' -> 'par3'
    leaderboardScoreMode: 'points', // League score display mode: 'points' -> 'gross' -> 'nett' -> 'par3'
    activeTab: null,              // ID of currently visible view panel (e.g. 'tab-weekly')
    leaderboardWeek: 0,           // Historical week selector for Winter League (0 = latest)
    leaderboardSortCol: null,     // Active sorting column on Winter League leaderboard
    leaderboardSortDir: 'desc',   // Direction of leaderboard sorting: 'asc' or 'desc'
    selectedWeek: 0,              // Active week number for Weekend Stableford sweep
    weeklySortCol: null,          // Active sorting column on Weekly Stableford ('pos' | 'total' | 'cut')
    weeklySortDir: 'desc',        // Direction of Weekly Stableford sorting ('asc' | 'desc')
    eclecticWeek: 0,              // Historical week ceiling for Eclectic standings (0 = latest)
    eclecticScoringMode: 'total', // Eclectic scoring format: 'total' (Gross) or 'nett' (Strokes)
    eclecticConfig: null,         // Eclectic rules & default winner (eclectic.json)
    eclecticSortCol: null,        // Column to sort Eclectic standings by
    eclecticSortDir: 'desc',      // Direction for Eclectic sorting
    magic2sWeek: 0,               // Active week number for Magic 2's sweep inspection
    magic2sWeeklyPots: new Map(), // Pre-calculated financial pots, rollovers, and winners per week
    magic2sConfig: null,          // Configuration rules for Magic 2's (synced with magic2s.json)
    prizesConfig: null,           // Sweep entry fee and distribution tiers (prizes.json)
    tabsConfig: null,             // Tab ordering, visibility, and custom info templates (tabs.json)
    lastmanWeek: 0,               // Active evaluation week for Last Man Standing
    parbingoWeek: 0,              // Historical round ceiling for Bingo standings
    parbingoEligibility: 'all',// Bingo eligibility filter: 'league' or 'all'
    bingoMode: 'nett',            // Bingo game mode: 'nett' (Net Birdies) or 'gross' (Gross Pars)
    bingoConfig: null,            // Bingo competition configuration (config/bingo.json)
    cupSubView: 'table',          // Cup subview mode: 'table' | 'fixtures' | 'pots' | 'bracket'
    cupWeek: 3,                   // Active week for cup fixtures inspection (defaults to cup startWeek)
    cupPotFilter: 'all',          // Fixture pot filter: 'all' | 1 | 2 | 3 | 4
    cupConfig: null,              // Cup configuration rules (config/cup.json)
    cupData: null,                // Precalculated cup data (pots, fixtures, unified standings, bracket)
    statsSortCol: 'hole',         // Course Statistics active sorting column
    statsSortDir: 'asc',          // Direction of stats sorting: 'asc' or 'desc'
    fixturesConfig: null,         // Fixtures config (config/fixtures.json)
    fixturesFilter: 'upcoming',   // Active filter for fixtures: 'upcoming' (future) | 'completed'
    fixturesSeason: 'winter',     // Season toggle for fixtures: 'winter' | 'summer'
    fixturesDayFilter: 'Saturday', // Day filter for fixtures: 'Saturday' (default for summer) | 'Wednesday' | 'other' | 'all'
    competitionsConfig: null,     // Master Competitions configuration (config/competitions.json)
    bonusConfig: null             // Bonus points configuration (config/bonus.json)
  };

  // Hole names mapping
  const COURSE_HOLE_NAMES = [
    'Devol', 'Stey Brae', 'Valley', 'Pylon 1', 'Pylon 2', 'Green Road',
    'Twa Burns', 'Auchentiber', 'Heathery Knowle', 'Plateau', 'Dykeside',
    'Auchenleck', 'Ardmore', 'Harelaw', 'Dougalls Walk', 'Benview',
    'Springwell', 'Clydeview'
  ];

  // DOM Elements
  const elements = {
    loadingState: document.getElementById('loading-state'),
    errorState: document.getElementById('error-state'),
    metaPar: document.getElementById('meta-par'),
    metaStrokeLimit: document.getElementById('meta-stroke-limit'),
    metaLatestWeek: document.getElementById('meta-latest-week'),

    tabButtons: document.querySelectorAll('.tab-btn'),
    tabNav: document.querySelector('.tab-nav'),
    mobileTabSelect: document.getElementById('mobile-tab-select'),
    viewPanels: document.querySelectorAll('.view-panel'),

    // Leaderboard
    leaderboardTbody: document.getElementById('leaderboard-tbody'),
    leaderboardSearch: document.getElementById('leaderboard-search'),
    leaderboardSubtitle: document.getElementById('leaderboard-subtitle'),
    leaderboardWeekSelect: document.getElementById('leaderboard-week-select'),
    btnLeaderboardPrev: document.getElementById('btn-leaderboard-prev'),
    btnLeaderboardNext: document.getElementById('btn-leaderboard-next'),

    // Weekly
    weekSelect: document.getElementById('week-select'),
    weeklySearch: document.getElementById('weekly-search'),
    weeklySubtitle: document.getElementById('weekly-subtitle'),
    weeklyHideNonLeague: document.getElementById('weekly-hide-non-league'),
    weeklyShowGross: document.getElementById('weekly-show-gross'),
    weeklyTbody: document.getElementById('weekly-tbody'),
    btnWeeklyPrev: document.getElementById('btn-weekly-prev'),
    btnWeeklyNext: document.getElementById('btn-weekly-next'),

    // Eclectic
    eclecticTheadTr: document.getElementById('eclectic-thead-tr'),
    eclecticTbody: document.getElementById('eclectic-tbody'),
    eclecticSearch: document.getElementById('eclectic-search'),
    eclecticHideNonLeague: document.getElementById('eclectic-hide-non-league'),
    eclecticScoringMode: document.getElementById('eclectic-scoring-mode'),
    eclecticSubtitle: document.getElementById('eclectic-subtitle'),
    eclecticWeekSelect: document.getElementById('eclectic-week-select'),
    btnEclecticPrev: document.getElementById('btn-eclectic-prev'),
    btnEclecticNext: document.getElementById('btn-eclectic-next'),

    // Magic 2's
    magic2sWeekSelect: document.getElementById('magic2s-week-select'),
    magic2sSearch: document.getElementById('magic2s-search'),
    magic2sSubtitle: document.getElementById('magic2s-subtitle'),
    btnMagic2sPrev: document.getElementById('btn-magic2s-prev'),
    btnMagic2sNext: document.getElementById('btn-magic2s-next'),
    magic2sDrawCard: document.getElementById('magic2s-draw-card'),
    magic2sMetricsCard: document.getElementById('magic2s-metrics-card'),
    magic2sWeeklyTbody: document.getElementById('magic2s-weekly-tbody'),


    // Last Man Standing
    lastmanBanner: document.getElementById('lastman-banner'),
    lastmanSubtitle: document.getElementById('lastman-subtitle'),
    lastmanSearch: document.getElementById('lastman-search'),
    lastmanTheadTr: document.getElementById('lastman-thead-tr'),
    lastmanTbody: document.getElementById('lastman-tbody'),
    lastmanWeekSelect: document.getElementById('lastman-week-select'),
    btnLastmanPrev: document.getElementById('btn-lastman-prev'),
    btnLastmanNext: document.getElementById('btn-lastman-next'),
    lastmanCfgPoints: document.getElementById('lastman-cfg-points'),
    lastmanCfgOrder: document.getElementById('lastman-cfg-order'),
    lastmanCfgEligibility: document.getElementById('lastman-cfg-eligibility'),
    lastmanCfgLives: document.getElementById('lastman-cfg-lives'),
    lastmanCfgHideUnplayed: document.getElementById('lastman-cfg-hide-unplayed'),
    lastmanSettingsBar: document.getElementById('lastman-settings-bar'),
    btnResetLastmanCfg: document.getElementById('btn-reset-lastman-cfg'),

    // Bingo (Gross Pars & Net Birdies)
    bingoModeToggleGroup: document.getElementById('bingo-mode-toggle-group'),
    btnBingoModeGross: document.getElementById('btn-bingo-mode-gross'),
    btnBingoModeNett: document.getElementById('btn-bingo-mode-nett'),
    parbingoWeekSelect: document.getElementById('parbingo-week-select'),
    btnParbingoPrev: document.getElementById('btn-parbingo-prev'),
    btnParbingoNext: document.getElementById('btn-parbingo-next'),
    parbingoEligibilityGroup: document.getElementById('parbingo-eligibility-group'),
    parbingoFilterEligibility: document.getElementById('parbingo-filter-eligibility'),
    parbingoSearch: document.getElementById('parbingo-search'),
    parbingoBanner: document.getElementById('parbingo-banner'),
    parbingoSubtitle: document.getElementById('parbingo-subtitle'),
    parbingoTheadTr: document.getElementById('parbingo-thead-tr'),
    parbingoTbody: document.getElementById('parbingo-tbody'),

    // Winter League Cup (Concept Feature - /cup)
    cupSubtitle: document.getElementById('cup-subtitle'),
    btnCupModeTable: document.getElementById('btn-cup-mode-table'),
    btnCupModeFixtures: document.getElementById('btn-cup-mode-fixtures'),
    btnCupModePots: document.getElementById('btn-cup-mode-pots'),
    btnCupModeBracket: document.getElementById('btn-cup-mode-bracket'),
    btnCupPrev: document.getElementById('btn-cup-prev'),
    cupWeekSelect: document.getElementById('cup-week-select'),
    btnCupNext: document.getElementById('btn-cup-next'),
    cupPotSelect: document.getElementById('cup-pot-select'),
    cupSearch: document.getElementById('cup-search'),
    cupViewTable: document.getElementById('cup-view-table'),
    cupViewFixtures: document.getElementById('cup-view-fixtures'),
    cupViewPots: document.getElementById('cup-view-pots'),
    cupViewBracket: document.getElementById('cup-view-bracket'),
    cupStandingsTbody: document.getElementById('cup-standings-tbody'),
    cupFixturesContainer: document.getElementById('cup-fixtures-container'),
    btnCupDesktopPrev: document.getElementById('btn-cup-desktop-prev'),
    cupDesktopWeekSelect: document.getElementById('cup-desktop-week-select'),
    btnCupDesktopNext: document.getElementById('btn-cup-desktop-next'),
    cupDesktopFixturesNav: document.getElementById('cup-desktop-fixtures-nav'),
    cupDesktopFixturesContainer: document.getElementById('cup-desktop-fixtures-container'),
    cupPotsContainer: document.getElementById('cup-pots-container'),
    cupBracketContainer: document.getElementById('cup-bracket-container'),
    cupBracketRoundSelect: document.getElementById('cup-bracket-round-select'),
    btnCupBracketPrev: document.getElementById('btn-cup-bracket-prev'),
    btnCupBracketNext: document.getElementById('btn-cup-bracket-next'),

    // Course Statistics
    statsSubtitle: document.getElementById('stats-subtitle'),
    statsRoundFilter: document.getElementById('stats-round-filter'),
    statsMetricsGrid: document.getElementById('stats-metrics-grid'),
    statsTbody: document.getElementById('stats-tbody'),
    statsTfoot: document.getElementById('stats-tfoot'),

    // Fixtures View
    fixturesSubtitle: document.getElementById('fixtures-subtitle'),
    fixturesSearch: document.getElementById('fixtures-search'),
    btnFixturesSeasonToggle: document.getElementById('btn-fixtures-season-toggle'),
    btnFixturesStatusToggle: document.getElementById('btn-fixtures-status-toggle'),
    btnFixturesDayToggle: document.getElementById('btn-fixtures-day-toggle'),
    fixturesTbody: document.getElementById('fixtures-tbody'),

    // Local file protocol notice
    localProtocolBanner: document.getElementById('local-protocol-banner'),
    localNoticeClose: document.getElementById('local-notice-close')
  };

  /**
   * Helper: Round number to 1 decimal place with IEEE-754 precision correction
   */
  function round1(val) {
    if (val === null || val === undefined) return 0;
    return Math.round((val + Number.EPSILON) * 10) / 10;
  }

  /**
   * Helper: Extract surname for sorting
   */
  function getSurname(name) {
    if (!name) return '';
    const parts = name.trim().split(/\s+/);
    return parts[parts.length - 1].toLowerCase();
  }

  /**
   * Helper: Render Stableford point chip with user colour-coding:
   * 0 points = red
   * 1 point  = yellow
   * 2 points = light green
   * 3 points = mid green
   * 4 points = dark green
   * 5+ points = orange
   */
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

  /**
   * Format player handicap display: HCI (strokes) e.g. "8.4 (8)"
   * Displays both the exact Handicap Index (1 decimal place) and playing strokes in brackets.
   * Standard handicaps are unsigned numbers; plus handicaps (< 0) are shown with a "+" prefix.
   */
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

  /**
   * Render a color-coded Gross score chip relative to hole par
   * - <= Par - 2: Eagle or better (dark green)
   * - Par - 1: Birdie (mid green)
   * - Par: Par (light green)
   * - Par + 1: Bogey (yellow)
   * - >= Par + 2: Double bogey or worse (red)
   * - 0 / NR: Grey 'NR' chip
   */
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

  /**
   * Build tooltip for a hole cell showing Gross Score, Handicap Strokes, and Stroke Index
   */
  function buildHoleTooltip(round, holeIndex) {
    if (!round) return '';
    const hole = (state.course && Array.isArray(state.course.holes)) ? state.course.holes[holeIndex] : null;
    const par = hole ? hole.par : '-';
    const si = hole ? hole.si : '-';
    const gross = (round.grossScores && round.grossScores[holeIndex] !== undefined) ? round.grossScores[holeIndex] : '-';
    const strokes = (round.holeStrokes && round.holeStrokes[holeIndex] !== undefined) ? round.holeStrokes[holeIndex] : 0;
    const pt = (round.holePoints && round.holePoints[holeIndex] !== undefined) ? round.holePoints[holeIndex] : '-';
    return `Hole ${holeIndex + 1} (Par ${par}, Stroke Index ${si}) • Gross: ${gross} • Strokes: ${strokes} • ${pt} pts`;
  }

  /**
   * Calculate Playing Handicap according to WHS Course Handicap Formula:
   * Formula: Playing Handicap = round( Allowance * ( HandicapIndex * (Slope / 113) + (CourseRating - Par) ) )
   * At Port Glasgow Golf Club:
   *   - Par: 67
   *   - Course Rating: 66.0
   *   - Slope Rating: 113
   *   - Handicap Allowance: 100% (1.0)
   * Capped at course.strokeLimit (default 36 strokes maximum).
   */
  function calculatePlayingHandicap(hci, course) {
    if (hci === null || hci === undefined || isNaN(hci)) return 0;
    if (!course) return Math.min(36, Math.max(0, Math.round(hci)));
    const allowance = course.allowance !== undefined ? course.allowance : 1.0;
    const slopeRating = course.slopeRating !== undefined ? course.slopeRating : 113;
    const courseRating = course.courseRating !== undefined ? course.courseRating : 67.0;
    const par = course.par !== undefined ? course.par : 67;
    const strokeLimit = course.strokeLimit !== undefined ? course.strokeLimit : 36;
    const raw = allowance * (hci * (slopeRating / 113) + (courseRating - par));
    const rounded = Math.round(raw);
    return Math.min(strokeLimit, rounded);
  }

  /**
   * Retrieves a player's active entering Handicap Index (HCI) for a specific competition week,
   * accounting for all cumulative cuts and relief earned in prior weeks (1 to targetWeek - 1).
   * For targetWeek <= 1, returns the player's original starting handicap (origHCI).
   *
   * @param {string|number} memberId - Player's unique membership ID
   * @param {number} targetWeek - Target competition week (1 to 18)
   * @returns {number} Entering HCI rounded to 1 decimal place
   */
  function getPlayerEnteringHciAtWeek(memberId, targetWeek) {
    const p = state.processedMembers ? state.processedMembers.get(String(memberId)) : null;
    const tWeek = Number(targetWeek) || 1;
    const adHoc = getAdHocCutForPlayer(memberId, tWeek);
    if (!p) {
      const raw = state.members ? state.members.find(m => String(m.memberId) === String(memberId)) : null;
      return raw ? round1(raw.origHCI + adHoc) : 0;
    }
    if (tWeek <= 1) {
      return round1(p.origHCI + adHoc);
    }
    let cutsPrior = 0;
    for (let w = 1; w < tWeek; w++) {
      const cut = p.weeklyCuts ? p.weeklyCuts.get(w) : null;
      if (cut !== null && cut !== undefined && !isNaN(cut)) {
        cutsPrior = round1(cutsPrior + cut);
      }
    }
    return round1(p.origHCI + cutsPrior + adHoc);
  }

  /**
   * Retrieves a player's active current Handicap Index (HCI) including all cumulative cuts up to the latest week.
   *
   * @param {string|number} memberId - Player's unique membership ID
   * @returns {number} Current HCI rounded to 1 decimal place
   */
  function getPlayerCurrentHci(memberId) {
    const p = state.processedMembers ? state.processedMembers.get(String(memberId)) : null;
    const targetWeek = state.latestWeek || 1;
    const adHocTarget = getAdHocCutForPlayer(memberId, targetWeek);
    const adHocNext = getAdHocCutForPlayer(memberId, targetWeek + 1);
    const adHoc = (targetWeek >= 20) ? adHocTarget : (adHocNext !== 0 ? adHocNext : adHocTarget);
    if (!p) {
      const raw = state.members ? state.members.find(m => String(m.memberId) === String(memberId)) : null;
      return raw ? round1(raw.origHCI + adHoc) : 0;
    }
    return round1(p.origHCI + (p.cumulativeCuts || 0) + adHoc);
  }

  /**
   * Handicap Cut & Adjustment Engine (Configured via config/cuts.json)
   * 
   * Evaluates weekly round Stableford points (P) against player's active entering HCI:
   * 1. Handicap Relief / Increase (P < 30):
   *    Adds +0.1 to handicap index (increaseAdjustment).
   * 2. Buffer Zone (30 <= P < 36):
   *    No adjustment (0.0).
   * 3. Progressive Cut (36 <= P < 43):
   *    Cut = -1 * (baseCut + (P - 36) * cutPerPoint), capped at the tier's capCut.
   * 4. Buffer Cap Cut (P >= 43):
   *    Player receives the full maximum tier reduction (capCut, e.g. -1.0 to -2.0).
   */
  function calculateCut(totalPoints, activeHCI, cutsConfig) {
    if (!cutsConfig) return 0.0;

    const increasePts = cutsConfig.increasePoints !== undefined ? cutsConfig.increasePoints : 30;
    const increaseAdj = cutsConfig.increaseAdjustment !== undefined ? cutsConfig.increaseAdjustment : 0.1;
    const triggerPts = cutsConfig.triggerPoints !== undefined ? cutsConfig.triggerPoints : 36;
    const capPts = cutsConfig.bufferCapPoints !== undefined ? cutsConfig.bufferCapPoints : 43;
    const defaultCutPerPt = cutsConfig.defaultCutPerPoint !== undefined ? Math.abs(cutsConfig.defaultCutPerPoint) : 0.1;

    // 1. Scoring below increase threshold: handicap increases (+0.1)
    if (increasePts !== null && totalPoints < increasePts) {
      return round1(Math.abs(increaseAdj));
    }

    // 2. Buffer zone: no adjustment (0.0)
    if (totalPoints < triggerPts) {
      return 0.0;
    }

    // 3. Locate active tier based on activeHCI
    let tier = null;
    if (Array.isArray(cutsConfig.tiers) && cutsConfig.tiers.length > 0) {
      tier = cutsConfig.tiers.find(t => activeHCI >= t.minHci - 0.001 && activeHCI <= t.maxHci + 0.001);
      if (!tier) {
        if (activeHCI < cutsConfig.tiers[0].minHci) {
          tier = cutsConfig.tiers[0];
        } else {
          tier = cutsConfig.tiers[cutsConfig.tiers.length - 1];
        }
      }
    }

    const tierNum = tier ? (tier.tier || 1) : 1;
    const baseCut = tier && tier.baseCut !== undefined
      ? Math.abs(tier.baseCut)
      : (tierNum * 0.1);

    const cutPerPoint = tier && tier.cutPerPoint !== undefined
      ? Math.abs(tier.cutPerPoint)
      : defaultCutPerPt;

    const capCut = tier && tier.capCut !== undefined
      ? Math.abs(tier.capCut)
      : (1.0 + (tierNum - 1) * 0.2);

    // 4. Maximum buffer cap check (e.g. 43+ points)
    if (capPts !== null && capPts !== undefined && totalPoints >= capPts) {
      return -1 * round1(capCut);
    }

    // 5. Progressive cut calculation: baseCut + (points above trigger * cutPerPoint)
    const pointsAboveTrigger = totalPoints - triggerPts;
    const calculatedCut = baseCut + (pointsAboveTrigger * cutPerPoint);

    // Apply cap if calculated cut exceeds capCut
    const finalCut = (capCut !== null && calculatedCut > capCut) ? capCut : calculatedCut;
    return -1 * round1(finalCut);
  }

  /**
   * Retrieves any active ad-hoc handicap cut / adjustment for a player at a given week.
   * Configured via config/cuts.json (adHocCuts array).
   *
   * @param {string|number} memberId - Player membership ID
   * @param {number} weekNum - Competition week number
   * @returns {number} Net ad-hoc cut adjustment (e.g. -1.0) or 0.0
   */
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

  /**
   * Returns all ad-hoc cut objects that apply to a player.
   *
   * @param {string|number} memberId - Player membership ID
   * @returns {Array<Object>} List of ad-hoc cut records
   */
  function getAdHocCutsListForPlayer(memberId) {
    if (!state.cutsConfig || !Array.isArray(state.cutsConfig.adHocCuts)) return [];
    const mIdStr = String(memberId).trim();
    return state.cutsConfig.adHocCuts.filter(e => String(e.memberId).trim() === mIdStr);
  }

  const DEFAULT_BONUS_CONFIG = {
    enabled: true,
    rules: []
  };

  /**
   * Returns all enabled bonus rules from config/bonus.json that apply to a given week.
   */
  function getActiveBonusRulesForWeek(weekNum, bonusConfig) {
    const cfg = bonusConfig || state.bonusConfig;
    if (!cfg || cfg.enabled === false || !Array.isArray(cfg.rules)) return [];
    const w = Number(weekNum) || 0;
    return cfg.rules.filter(rule => {
      if (!rule || rule.enabled === false) return false;
      const rw = rule.weekNum;
      if (rw === 0 || rw === 'all' || rw === '*') return true;
      return Number(rw) === w;
    });
  }

  /**
   * Evaluates bonus points for a single round based on active rules for that week.
   * Bonus points are added AFTER handicap cuts are calculated and apply to
   * Weekend Stableford, Winter League, and Cup (never to handicapping or other competitions).
   */
  function evaluateBonusRulesForRound(weekNum, holePoints, course, bonusConfig) {
    const activeRules = getActiveBonusRulesForWeek(weekNum, bonusConfig);
    const holeBonusPoints = new Array(18).fill(0);
    if (activeRules.length === 0) {
      return { bonusPoints: 0, holeBonusPoints, activeLabels: [] };
    }

    const holes = (course && Array.isArray(course.holes)) ? course.holes : [];
    const activeLabels = [];
    let flatBonus = 0;

    activeRules.forEach(rule => {
      const type = String(rule.type || '').toLowerCase();
      const mult = (typeof rule.multiplier === 'number' && rule.multiplier > 1) ? (rule.multiplier - 1) : 1;
      if (rule.label) activeLabels.push(rule.label);

      if (type === 'double_par3' || type === 'double_par4' || type === 'double_par5') {
        const targetPar = type === 'double_par3' ? 3 : (type === 'double_par4' ? 4 : 5);
        for (let h = 0; h < 18; h++) {
          const holePar = holes[h] ? Number(holes[h].par) : 0;
          if (holePar === targetPar) {
            holeBonusPoints[h] += (Number(holePoints[h]) || 0) * mult;
          }
        }
      } else if (type === 'double_holes' && Array.isArray(rule.holes)) {
        const targetSet = new Set(rule.holes.map(n => Number(n)));
        for (let h = 0; h < 18; h++) {
          if (targetSet.has(h + 1)) {
            holeBonusPoints[h] += (Number(holePoints[h]) || 0) * mult;
          }
        }
      } else if (type === 'double_magic2s') {
        const m2Cfg = state.magic2sConfig || DEFAULT_MAGIC2S_CONFIG;
        const drawnHoles = (m2Cfg && m2Cfg.weeks && Array.isArray(m2Cfg.weeks[String(weekNum)]))
          ? m2Cfg.weeks[String(weekNum)].map(n => Number(n)).filter(n => n >= 1 && n <= 18)
          : [];
        const targetSet = new Set(drawnHoles);
        for (let h = 0; h < 18; h++) {
          if (targetSet.has(h + 1)) {
            holeBonusPoints[h] += (Number(holePoints[h]) || 0) * mult;
          }
        }
      } else if (type === 'flat_per_round') {
        flatBonus += Number(rule.flatPoints) || 0;
      }
    });

    const holeBonusSum = holeBonusPoints.reduce((a, b) => a + b, 0);
    return {
      bonusPoints: holeBonusSum + flatBonus,
      holeBonusPoints,
      activeLabels
    };
  }

  // Default Magic 2's configuration: 20 combinations of 3 par-3 holes from course [1, 9, 12, 13, 17, 18]
  const DEFAULT_MAGIC2S_CONFIG = {
    competitionName: "Magic 2's",
    par3Holes: [1, 9, 12, 13, 17, 18],
    allowPar4And5Twos: true,
    weeks: {
      "1": [9, 12, 17],
      "2": [1, 9, 13],
      "3": [1, 9, 17],
      "4": [1, 9, 18],
      "5": [1, 12, 13],
      "6": [1, 12, 17],
      "7": [1, 12, 18],
      "8": [1, 13, 17],
      "9": [1, 13, 18],
      "10": [1, 17, 18],
      "11": [9, 12, 13],
      "12": [1, 9, 12],
      "13": [9, 12, 18],
      "14": [9, 13, 17],
      "15": [9, 13, 18],
      "16": [9, 17, 18],
      "17": [12, 13, 17],
      "18": [12, 13, 18],
      "19": [12, 17, 18],
      "20": [13, 17, 18]
    }
  };

  // Default Prizes configuration: Sweep fee £2.00, Magic 2's fee £1.00
  const DEFAULT_PRIZES_CONFIG = {
    sweep: {
      entryFee: 2.00,
      description: "Weekend Stableford Sweep prize fund (£2 per entrant) and payout percentages based on field size",
      tiers: [
        { minEntrants: 16, shares: [0.50, 0.30, 0.20], description: "16+ players: 1st 50%, 2nd 30%, 3rd 20%" },
        { minEntrants: 10, shares: [0.65, 0.35], description: "10-15 players: 1st 65%, 2nd 35%" }
      ]
    },
    magic2s: {
      entryFee: 1.00,
      eligibility: "league_only",
      description: "Magic 2's competition: £1 entry fee per round entrant. Total fund is total entrants x £1. League prize pot is league entrants x £1. Only league members are eligible to win."
    }
  };

  // Default Last Man Standing Configuration
  const DEFAULT_LASTMAN_CONFIG = {
    pointsToSurvive: 2,
    initialLives: 3,
    eligibility: 'league',
    holeOrder: 'si_desc',
    hideUnplayedEliminations: false,
    hideCompetitionSettings: false,
    hideBanner: false
  };

  // Default Winter Season Fixtures Configuration (20-week schedule)
  const DEFAULT_FIXTURES_CONFIG = {
    competitionName: 'Winter Season Fixtures',
    description: 'Port Glasgow Golf Club Winter Season 2026/27 Fixtures Schedule',
    season: 'winter',
    totalWeeks: 20,
    fixtures: [
      { week: 1, season: 'winter', day: 'Weekend', name: 'Winter Sweep #1', date: '31 Oct 26 - 01 Nov 26', format: 'Stableford', status: 'completed', winner: '' },
      { week: 2, season: 'winter', day: 'Weekend', name: 'Winter Sweep #2', date: '07 Nov 26 - 08 Nov 26', format: 'Stableford', status: 'completed', winner: '' },
      { week: 3, season: 'winter', day: 'Weekend', name: 'Winter Sweep #3', date: '14 Nov 26 - 15 Nov 26', format: 'Stableford • Matchplay', cupStage: 'Cup Group Stage 1', status: 'upcoming', winner: '' },
      { week: 4, season: 'winter', day: 'Weekend', name: 'Winter Sweep #4', date: '21 Nov 26 - 22 Nov 26', format: 'Stableford • Matchplay', cupStage: 'Cup Group Stage 2', status: 'upcoming', winner: '' },
      { week: 5, season: 'winter', day: 'Weekend', name: 'Winter Sweep #5', date: '28 Nov 26 - 29 Nov 26', format: 'Stableford • Matchplay', cupStage: 'Cup Group Stage 3', status: 'upcoming', winner: '' },
      { week: 6, season: 'winter', day: 'Weekend', name: 'Winter Sweep #6', date: '05 Dec 26 - 06 Dec 26', format: 'Stableford • Matchplay', cupStage: 'Cup Group Stage 4', status: 'upcoming', winner: '' },
      { week: 7, season: 'winter', day: 'Weekend', name: 'Winter Sweep #7', date: '12 Dec 26 - 13 Dec 26', format: 'Stableford • Matchplay', cupStage: 'Cup Group Stage 5', status: 'upcoming', winner: '' },
      { week: 8, season: 'winter', day: 'Weekend', name: 'Winter Sweep #8', date: '19 Dec 26 - 20 Dec 26', format: 'Stableford • Matchplay', cupStage: 'Cup Group Stage 6', status: 'upcoming', winner: '' },
      { week: 9, season: 'winter', day: 'Weekend', name: 'Winter Sweep #9', date: '26 Dec 26 - 27 Dec 26', format: 'Stableford • Matchplay', cupStage: 'Cup Group Stage 7', status: 'upcoming', winner: '' },
      { week: 10, season: 'winter', day: 'Weekend', name: 'Winter Sweep #10', date: '02 Jan 27 - 03 Jan 27', format: 'Stableford • Matchplay', cupStage: 'Cup Group Stage 8', status: 'upcoming', winner: '' },
      { week: 11, season: 'winter', day: 'Weekend', name: 'Winter Sweep #11', date: '09 Jan 27 - 10 Jan 27', format: 'Stableford • Matchplay', cupStage: 'Cup Group Stage 9', status: 'upcoming', winner: '' },
      { week: 12, season: 'winter', day: 'Weekend', name: 'Winter Sweep #12', date: '16 Jan 27 - 17 Jan 27', format: 'Stableford • Matchplay', cupStage: 'Cup: Round of 16', status: 'upcoming', winner: '' },
      { week: 13, season: 'winter', day: 'Weekend', name: 'Winter Sweep #13', date: '23 Jan 27 - 24 Jan 27', format: 'Stableford • Matchplay', cupStage: 'Cup: Quarter-Finals', status: 'upcoming', winner: '' },
      { week: 14, season: 'winter', day: 'Weekend', name: 'Winter Sweep #14', date: '30 Jan 27 - 31 Jan 27', format: 'Stableford • Matchplay', cupStage: 'Cup: Semi-Finals', status: 'upcoming', winner: '' },
      { week: 15, season: 'winter', day: 'Weekend', name: 'Winter Sweep #15', date: '06 Feb 27 - 07 Feb 27', format: 'Stableford • Matchplay', cupStage: 'Cup: Final', status: 'upcoming', winner: '' },
      { week: 16, season: 'winter', day: 'Weekend', name: 'Winter Sweep #16', date: '13 Feb 27 - 14 Feb 27', format: 'Stableford', status: 'upcoming', winner: '' },
      { week: 17, season: 'winter', day: 'Weekend', name: 'Winter Sweep #17', date: '20 Feb 27 - 21 Feb 27', format: 'Stableford', status: 'upcoming', winner: '' },
      { week: 18, season: 'winter', day: 'Weekend', name: 'Winter Sweep #18', date: '27 Feb 27 - 28 Feb 27', format: 'Stableford', status: 'upcoming', winner: '' },
      { week: 19, season: 'winter', day: 'Weekend', name: 'Winter Sweep #19', date: '06 Mar 27 - 07 Mar 27', format: 'Stableford', status: 'upcoming', winner: '' },
      { week: 20, season: 'winter', day: 'Weekend', name: 'Winter Sweep #20', date: '13 Mar 27 - 14 Mar 27', format: 'Stableford', status: 'upcoming', winner: '' }
    ]
  };

  function getFormatBadgeClass(format) {
    if (!format) return 'format-stableford';
    const f = format.toLowerCase();
    if (f.includes('stableford')) return 'format-stableford';
    if (f.includes('matchplay') || f.includes('match')) return 'format-matchplay';
    if (f.includes('strokeplay') || f.includes('stroke') || f.includes('medal')) return 'format-strokeplay';
    if (f.includes('scratch') || f.includes('gross')) return 'format-scratch';
    if (f.includes('eclectic')) return 'format-eclectic';
    return 'format-default';
  }

  // Default Navigation Tabs Visibility, Mobile Display, and Ordering configuration
  const DEFAULT_TABS_CONFIG = {
    "infoStyles": {
      "desktop": {
        "fontSize": "0.825rem",
        "color": "#475569",
        "fontFamily": "inherit"
      },
      "mobile": {
        "fontSize": "0.78rem",
        "color": "#475569",
        "fontFamily": "inherit"
      }
    },
    "mobileOptions": {
      "hideWeekNavButtons": false,
      "hideWeekNavEntirely": false,
      "hidePlayerSearch": false,
      "hideNonLeagueToggle": false,
      "hideLastManInfo": false,
      "hideLastManStatusDropdown": false
    },
    "tab-weekly": { "name": "STABLEFORD", "icon": "📅", "order": 1, "hideDesktop": false, "hideMobile": false, "infoText": "Individual Stableford • countback for ties{/} • {sweep_entrants} this week • Sweep Pot: {sweep_pot}{/} • 1st: {sweep_1st_pize} • 2nd: {sweep_2nd_pize} • 3rd: {sweep_3rd_pize}" },
    "tab-leaderboard": { "name": "LEAGUE", "icon": "🏆", "order": 2, "hideDesktop": false, "hideMobile": false, "infoText": "BEST 10 STABLEFORD SCORES{/} • HIGHEST SCORE TIE-BREAKS{/} • {league_players_active_week} PLAYED WEEK {active_week_number} • NEW HANDICAPS SHOW" },
    "tab-magic2s": { "name": "MAGIC 2'S", "icon": "🪄", "order": 3, "hideDesktop": false, "hideMobile": false, "infoText": "Score a gross 2 on randomly selected par 3s{/} • a 2 on any par 4/5 also qualifies Prize roll over{/} • Open to league members only{/} • Weekly Prize Pot: {twos_pot}" },
    "tab-lastman": { "name": "LAST MAN STANDING", "icon": "⚔️", "order": 4, "hideDesktop": false, "hideMobile": false, "infoText": "Score 1 point on hole {active_hole} to proceed{/} • {alive_count} of {total_count} Players Still Standing after week {active_hole}{/} • Next hole is {next_hole}" },
    "tab-eclectic": { "name": "ECLECTIC", "icon": "🎯", "order": 5, "hideDesktop": false, "hideMobile": true, "infoText": "Best Stableford score on each hole accumulated across all rounds" },
    "tab-parbingo": { "name": "BINGO", "icon": "🎱", "order": 6, "hideDesktop": false, "hideMobile": true, "infoText": "First player to record a net birdie score on every hole wins" },
    "tab-cup": { "name": "CUP", "icon": "🏆", "order": 7, "hideDesktop": true, "hideMobile": true, "infoText": "Matchplay • 5 Handicap Pots • 9 Rounds{/} • Top 16 Advance to Knockout{/} • 3pt for win • 1pt for a draw • 0 for a loss{/} • 0 points if player doesn't play" },
    "tab-stats": { "name": "STATS", "icon": "📊", "order": 8, "hideDesktop": false, "hideMobile": true, "infoText": "Course hole statistics and scoring averages across all competition round" },
    "tab-fixtures": { "name": "FIXTURES", "icon": "🗓️", "order": 9, "hideDesktop": false, "hideMobile": false, "infoText": "Winter Season Schedule • 20 Weekly Winter Sweeps\nShowing fixtures, competition dates, and confirmed winners" }
  };

  // Default Cup Configuration
  const DEFAULT_CUP_CONFIG = {
    competitionName: "Cup",
    startWeek: 3,
    potsCount: 5,
    potSize: 10,
    totalPlayers: 50,
    groupWeeks: 9,
    scoring: { winPoints: 3, drawPoints: 1, lossPoints: 0 },
    knockout: { qualifiers: 16, roundOf16Week: 12, quarterFinalsWeek: 13, semiFinalsWeek: 14, finalWeek: 15 }
  };

  // Default Eclectic Configuration
  const DEFAULT_ECLECTIC_CONFIG = {
    winner: "total",
    hideWinnerDropdown: true,
    hideNonMembers: true
  };

  // Default Bingo Configuration
  const DEFAULT_BINGO_CONFIG = {
    winner: "nett",
    hideModeOptions: true,
    hideProgressBanner: true,
    eligibility: "all",
    hideEligibility: true
  };

  // Embedded sample dataset for offline / local file protocol preview (file://)
  const FALLBACK_DATA = {
    tabsConfig: DEFAULT_TABS_CONFIG,
    course: {
      par: 67,
      courseRating: 67.0,
      slopeRating: 113,
      allowance: 1.0,
      strokeLimit: 36,
      holes: [
        { hole: 1, name: "Devol", par: 3, si: 13 },
        { hole: 2, name: "Stey Brae", par: 4, si: 5 },
        { hole: 3, name: "Valley", par: 4, si: 17 },
        { hole: 4, name: "Pylon 1", par: 5, si: 9 },
        { hole: 5, name: "Pylon 2", par: 4, si: 1 },
        { hole: 6, name: "Green Road", par: 4, si: 7 },
        { hole: 7, name: "Twa Burns", par: 4, si: 11 },
        { hole: 8, name: "Auchentiber", par: 3, si: 15 },
        { hole: 9, name: "Heathery Knowle", par: 4, si: 3 },
        { hole: 10, name: "Plateau", par: 5, si: 18 },
        { hole: 11, name: "Dykeside", par: 3, si: 16 },
        { hole: 12, name: "Auchenleck", par: 4, si: 4 },
        { hole: 13, name: "Ardmore", par: 3, si: 6 },
        { hole: 14, name: "Harelaw", par: 4, si: 14 },
        { hole: 15, name: "Dougalls Walk", par: 4, si: 12 },
        { hole: 16, name: "Benview", par: 4, si: 2 },
        { hole: 17, name: "Springwell", par: 3, si: 8 },
        { hole: 18, name: "Clydeview", par: 3, si: 10 }
      ]
    },
    cutsConfig: {
      triggerPoints: 36,
      bufferCapPoints: 43,
      increasePoints: 30,
      increaseAdjustment: 0.1,
      tiers: [
        { tier: 1, minHci: 0.0, maxHci: 5.0, capCut: -1.0 },
        { tier: 2, minHci: 5.1, maxHci: 10.0, capCut: -1.2 },
        { tier: 3, minHci: 10.1, maxHci: 15.0, capCut: -1.4 },
        { tier: 4, minHci: 15.1, maxHci: 20.0, capCut: -1.6 },
        { tier: 5, minHci: 20.1, maxHci: 25.0, capCut: -1.8 },
        { tier: 6, minHci: 25.1, maxHci: 99.9, capCut: -2.0 }
      ]
    },
    members: [
      { memberId: "4001584481", name: "Evan Conway", origHCI: 3.7, inLeague: true },
      { memberId: "4002937502", name: "Allan Aitchison", origHCI: 11.6, inLeague: false },
      { memberId: "4003112233", name: "Craig Ferguson", origHCI: 7.2, inLeague: true },
      { memberId: "4004556677", name: "Gordon McIntyre", origHCI: 14.3, inLeague: true },
      { memberId: "4005889900", name: "David Robertson", origHCI: 18.5, inLeague: true },
      { memberId: "4006123456", name: "Fraser Campbell", origHCI: 22.1, inLeague: true },
      { memberId: "4007654321", name: "Mark Stewart", origHCI: 9.8, inLeague: true },
      { memberId: "4008987654", name: "Callum Ross", origHCI: 15.0, inLeague: false },
      { memberId: "4009112244", name: "Scott Thomson", origHCI: 5.4, inLeague: true },
      { memberId: "4010334455", name: "Derek Miller", origHCI: 26.2, inLeague: true },
      { memberId: "4011556688", name: "Neil Henderson", origHCI: 12.0, inLeague: true },
      { memberId: "4012778899", name: "Graham Wallace", origHCI: 16.8, inLeague: true }
    ],
    weeks: [
      {
        weekNum: 1,
        weekStr: "01",
        rounds: [
          { memberId: "4001584481", gross: [3, 5, 4, 7, 4, 4, 4, 3, 5, 5, 3, 4, 3, 4, 4, 4, 3, 3] },
          { memberId: "4002937502", gross: [4, 5, 5, 6, 5, 4, 5, 4, 5, 6, 4, 5, 4, 5, 5, 5, 4, 4] },
          { memberId: "4003112233", gross: [3, 4, 4, 5, 4, 4, 4, 3, 4, 5, 3, 4, 4, 4, 4, 5, 3, 3] },
          { memberId: "4004556677", gross: [4, 5, 5, 6, 5, 5, 5, 4, 5, 6, 4, 5, 4, 5, 5, 5, 4, 3] },
          { memberId: "4005889900", gross: [4, 6, 5, 7, 5, 5, 6, 4, 6, 6, 4, 6, 4, 5, 5, 5, 4, 4] },
          { memberId: "4006123456", gross: [5, 6, 6, 7, 6, 6, 6, 4, 6, 7, 5, 6, 5, 6, 6, 6, 5, 4] },
          { memberId: "4007654321", gross: [3, 4, 5, 5, 5, 4, 4, 3, 5, 5, 4, 4, 4, 4, 5, 4, 3, 4] },
          { memberId: "4008987654", gross: [4, 5, 5, 6, 5, 5, 5, 3, 5, 6, 3, 5, 4, 5, 5, 5, 4, 4] },
          { memberId: "4009112244", gross: [3, 4, 4, 5, 4, 4, 4, 3, 4, 5, 3, 4, 3, 4, 4, 4, 3, 3] },
          { memberId: "4010334455", gross: [5, 6, 6, 7, 6, 6, 6, 5, 6, 7, 5, 6, 5, 6, 6, 6, 5, 5] },
          { memberId: "4011556688", gross: [4, 5, 4, 6, 5, 5, 5, 3, 5, 6, 4, 5, 4, 5, 4, 5, 4, 3] }
        ]
      },
      {
        weekNum: 2,
        weekStr: "02",
        rounds: [
          { memberId: "4001584481", gross: [3, 4, 4, 5, 4, 4, 4, 3, 4, 5, 3, 4, 3, 4, 4, 4, 3, 3] },
          { memberId: "4002937502", gross: [4, 5, 4, 5, 5, 4, 4, 3, 5, 5, 3, 4, 4, 4, 4, 4, 3, 3] },
          { memberId: "4003112233", gross: [3, 4, 4, 6, 5, 4, 4, 3, 4, 5, 4, 4, 3, 4, 5, 4, 3, 3] },
          { memberId: "4004556677", gross: [3, 4, 4, 5, 4, 4, 4, 3, 4, 5, 3, 4, 3, 4, 4, 4, 3, 3] },
          { memberId: "4005889900", gross: [4, 5, 4, 6, 5, 4, 5, 3, 5, 5, 4, 5, 3, 4, 4, 4, 3, 3] },
          { memberId: "4006123456", gross: [4, 5, 5, 6, 5, 5, 5, 4, 5, 6, 4, 5, 4, 5, 5, 5, 4, 3] },
          { memberId: "4007654321", gross: [3, 4, 4, 5, 4, 4, 4, 3, 4, 5, 3, 4, 3, 4, 4, 4, 3, 3] },
          { memberId: "4009112244", gross: [3, 4, 4, 5, 4, 4, 4, 3, 4, 5, 3, 4, 3, 4, 4, 4, 3, 3] },
          { memberId: "4010334455", gross: [4, 5, 5, 6, 5, 5, 5, 4, 5, 6, 4, 5, 4, 5, 5, 5, 4, 4] },
          { memberId: "4012778899", gross: [4, 5, 5, 6, 5, 4, 5, 4, 5, 5, 4, 5, 4, 5, 4, 5, 3, 3] }
        ]
      },
      {
        weekNum: 3,
        weekStr: "03",
        rounds: [
          { memberId: "4001584481", gross: [3, 4, 3, 5, 4, 4, 3, 3, 4, 5, 3, 4, 3, 4, 4, 4, 3, 3] },
          { memberId: "4002937502", gross: [4, 5, 4, 5, 5, 4, 5, 3, 4, 5, 4, 4, 3, 4, 5, 4, 3, 4] },
          { memberId: "4003112233", gross: [3, 4, 4, 5, 4, 4, 4, 3, 4, 5, 3, 4, 3, 4, 4, 4, 3, 3] },
          { memberId: "4004556677", gross: [4, 5, 4, 6, 5, 4, 4, 3, 5, 5, 3, 5, 4, 4, 4, 4, 3, 3] },
          { memberId: "4005889900", gross: [4, 5, 5, 6, 5, 5, 5, 4, 5, 6, 4, 5, 3, 5, 5, 5, 3, 4] },
          { memberId: "4007654321", gross: [3, 5, 4, 5, 4, 4, 4, 3, 4, 5, 3, 4, 3, 4, 4, 4, 3, 3] },
          { memberId: "4008987654", gross: [4, 4, 5, 5, 5, 4, 5, 3, 5, 5, 4, 4, 3, 4, 5, 4, 3, 3] },
          { memberId: "4009112244", gross: [3, 4, 4, 5, 4, 4, 4, 3, 4, 5, 3, 4, 3, 4, 4, 4, 3, 3] },
          { memberId: "4011556688", gross: [3, 5, 4, 5, 4, 4, 4, 3, 5, 5, 3, 4, 3, 4, 4, 4, 3, 3] },
          { memberId: "4012778899", gross: [4, 5, 4, 6, 5, 4, 5, 3, 5, 6, 4, 5, 3, 5, 4, 5, 3, 4] }
        ]
      }
    ],
    magic2sConfig: DEFAULT_MAGIC2S_CONFIG,
    prizesConfig: DEFAULT_PRIZES_CONFIG,
    eclecticConfig: DEFAULT_ECLECTIC_CONFIG,
    bingoConfig: DEFAULT_BINGO_CONFIG
  };

  /**
   * Data Discovery & Loading
   */
  async function loadData() {
    // 1. If running via file:// protocol (local preview without a web server)
    // Use window.GOLF_DATA (generated by process_raw.js from your raw CSVs)
    if (window.location.protocol === 'file:') {
      if (window.GOLF_DATA && window.GOLF_DATA.course && window.GOLF_DATA.members) {
        console.info('Running via file:// protocol. Loaded up-to-date dataset from data/data.js.');
        loadDataset(window.GOLF_DATA);
        return;
      }
      // If data.js is not present, use FALLBACK_DATA and display notice
      loadDataset(FALLBACK_DATA);
      if (elements.localProtocolBanner) {
        elements.localProtocolBanner.style.display = 'flex';
      }
      return;
    }

    try {
      // 2. Running via HTTP/HTTPS (GitHub Pages or local dev server)
      // Use cache: 'no-store' and cache-busting timestamp so Firefox NEVER serves stale cached JSON
      const ts = Date.now();
      const fetchOpts = { cache: 'no-store' };

      const fetchConfigWithFallback = async (cfgFile, legacyFile) => {
        try {
          const r1 = await fetch(`config/${cfgFile}?v=${ts}`, fetchOpts);
          if (r1.ok) return r1;
        } catch (_) {}
        if (legacyFile) {
          try {
            const r2 = await fetch(`data/${legacyFile}?v=${ts}`, fetchOpts);
            if (r2.ok) return r2;
          } catch (_) {}
        }
        return fetch(`config/${cfgFile}?v=${ts}`, fetchOpts);
      };

      const [courseRes, cutsRes, membersRes, lastmanRes, magic2sRes, prizesRes, tabsRes, cupRes, eclecticRes, bingoRes, fixturesRes, bonusRes] = await Promise.all([
        fetchConfigWithFallback('course.json', 'course.json'),
        fetchConfigWithFallback('cuts.json', 'cuts.json'),
        fetch(`data/members.json?v=${ts}`, fetchOpts),
        fetchConfigWithFallback('lastman.json', 'lastman_config.json').catch(() => null),
        fetchConfigWithFallback('magic2s.json', 'magic2s_config.json').catch(() => null),
        fetchConfigWithFallback('prizes.json', 'prizes_config.json').catch(() => null),
        fetchConfigWithFallback('tabs.json', 'tabs.json').catch(() => null),
        fetchConfigWithFallback('cup.json', null).catch(() => null),
        fetchConfigWithFallback('eclectic.json', null).catch(() => null),
        fetchConfigWithFallback('bingo.json', 'bingo_config.json').catch(() => null),
        fetchConfigWithFallback('fixtures.json', 'fixtures_config.json').catch(() => null),
        fetchConfigWithFallback('bonus.json', null).catch(() => null)
      ]);

      if (!courseRes.ok) throw new Error(`Could not load config/course.json (Status: ${courseRes.status})`);
      if (!cutsRes.ok) throw new Error(`Could not load config/cuts.json (Status: ${cutsRes.status})`);
      if (!membersRes.ok) throw new Error(`Could not load data/members.json (Status: ${membersRes.status})`);

      state.course = await courseRes.json();
      state.cutsConfig = await cutsRes.json();
      state.members = await membersRes.json();

      if (lastmanRes && lastmanRes.ok) {
        try {
          const cfg = await lastmanRes.json();
          state.lastmanConfig = Object.assign({}, state.lastmanConfig, cfg);
        } catch (e) {
          console.warn('Could not parse config/lastman.json', e);
        }
      }

      if (magic2sRes && magic2sRes.ok) {
        try {
          state.magic2sConfig = await magic2sRes.json();
        } catch (e) {
          console.warn('Could not parse config/magic2s.json', e);
        }
      }
      if (!state.magic2sConfig) {
        state.magic2sConfig = DEFAULT_MAGIC2S_CONFIG;
      }

      if (prizesRes && prizesRes.ok) {
        try {
          state.prizesConfig = await prizesRes.json();
        } catch (e) {
          console.warn('Could not parse config/prizes.json', e);
        }
      }
      if (!state.prizesConfig) {
        state.prizesConfig = DEFAULT_PRIZES_CONFIG;
      }

      if (tabsRes && tabsRes.ok) {
        try {
          state.tabsConfig = await tabsRes.json();
        } catch (e) {
          console.warn('Could not parse config/tabs.json', e);
        }
      }
      if (!state.tabsConfig) {
        state.tabsConfig = DEFAULT_TABS_CONFIG;
      }

      if (cupRes && cupRes.ok) {
        try {
          state.cupConfig = await cupRes.json();
        } catch (e) {
          console.warn('Could not parse config/cup.json', e);
        }
      }
      if (!state.cupConfig) {
        state.cupConfig = DEFAULT_CUP_CONFIG;
      }

      if (eclecticRes && eclecticRes.ok) {
        try {
          state.eclecticConfig = await eclecticRes.json();
        } catch (e) {
          console.warn('Could not parse config/eclectic.json', e);
        }
      }
      if (!state.eclecticConfig) {
        state.eclecticConfig = DEFAULT_ECLECTIC_CONFIG;
      }

      if (bingoRes && bingoRes.ok) {
        try {
          state.bingoConfig = await bingoRes.json();
        } catch (e) {
          console.warn('Could not parse config/bingo.json', e);
        }
      }
      if (!state.bingoConfig) {
        state.bingoConfig = DEFAULT_BINGO_CONFIG;
      }

      if (fixturesRes && fixturesRes.ok) {
        try {
          state.fixturesConfig = await fixturesRes.json();
        } catch (e) {
          console.warn('Could not parse config/fixtures.json', e);
        }
      }
      if (!state.fixturesConfig) {
        state.fixturesConfig = DEFAULT_FIXTURES_CONFIG;
      }

      if (bonusRes && bonusRes.ok) {
        try {
          state.bonusConfig = await bonusRes.json();
        } catch (e) {
          console.warn('Could not parse config/bonus.json', e);
        }
      }
      if (!state.bonusConfig) {
        state.bonusConfig = DEFAULT_BONUS_CONFIG;
      }

      // Sequential discovery from 01.json to 20.json
      const loadedWeeks = [];
      for (let w = 1; w <= 20; w++) {
        const weekStr = String(w).padStart(2, '0');
        try {
          const res = await fetch(`data/${weekStr}.json?v=${ts}`, fetchOpts);
          if (!res.ok) {
            break; // Halt on first 404 or missing week
          }
          const weekScores = await res.json();
          loadedWeeks.push({
            weekNum: w,
            weekStr: weekStr,
            rounds: Array.isArray(weekScores) ? weekScores : []
          });
        } catch (fetchErr) {
          break;
        }
      }

      state.weeksData = loadedWeeks;
      state.latestWeek = loadedWeeks.length > 0 ? loadedWeeks[loadedWeeks.length - 1].weekNum : 0;
      state.selectedWeek = state.latestWeek;
      state.leaderboardWeek = state.latestWeek;
      state.eclecticWeek = state.latestWeek;
      state.magic2sWeek = state.latestWeek;
      state.lastmanWeek = state.latestWeek;
      state.parbingoWeek = state.latestWeek;
      state.cupWeek = resolveDefaultCupWeek();

      // Process business logic & calculations
      processCompetitionEngine();
      updateHeaderMetadata();
      syncLastManSettingsControls();
      syncEclecticSettingsControls();
      syncBingoSettingsControls();

      elements.loadingState.style.display = 'none';
      renderAllViews();
      applyTabVisibility();

      const requestedTab = resolveRequestedTabFromUrl();
      if (requestedTab) {
        activateTab(requestedTab);
      } else {
        const ordered = getOrderedTabs();
        const isMobile = window.innerWidth <= 1024;
        const firstVis = ordered.find(t => isMobile ? !isTabHiddenOnMobile(t.id) : !isTabHiddenOnDesktop(t.id));
        if (firstVis) {
          activateTab(firstVis.id);
        }
      }

    } catch (err) {
      console.warn('Network fetch failed, falling back to bundled or local dataset:', err);
      if (window.GOLF_DATA && window.GOLF_DATA.course && window.GOLF_DATA.members) {
        loadDataset(window.GOLF_DATA);
      } else {
        loadDataset(FALLBACK_DATA);
        if (elements.localProtocolBanner) {
          elements.localProtocolBanner.style.display = 'flex';
        }
      }
    }
  }

  /**
   * Resolves the default Cup week to display (clamped to the Cup group stage range).
   */
  function resolveDefaultCupWeek() {
    const cupStartWeek = (state.cupConfig && typeof state.cupConfig.startWeek === 'number') ? state.cupConfig.startWeek : 1;
    const cupGroupWeeks = (state.cupConfig && typeof state.cupConfig.groupWeeks === 'number') ? state.cupConfig.groupWeeks : 9;
    const cupEndWeek = cupStartWeek + cupGroupWeeks - 1;
    if (state.latestWeek >= cupStartWeek && state.latestWeek <= cupEndWeek) {
      return state.latestWeek;
    }
    if (state.latestWeek > cupEndWeek) {
      return cupEndWeek;
    }
    return cupStartWeek;
  }

  function loadDataset(dataset) {
    state.course = dataset.course;
    state.cutsConfig = dataset.cutsConfig;
    state.members = dataset.members || [];
    state.weeksData = dataset.weeks || [];
    if (dataset.lastmanConfig) {
      state.lastmanConfig = Object.assign({}, state.lastmanConfig, dataset.lastmanConfig);
    }
    state.magic2sConfig = dataset.magic2sConfig || DEFAULT_MAGIC2S_CONFIG;
    state.prizesConfig = dataset.prizesConfig || DEFAULT_PRIZES_CONFIG;
    state.tabsConfig = dataset.tabsConfig || DEFAULT_TABS_CONFIG;
    state.cupConfig = dataset.cupConfig || state.cupConfig || DEFAULT_CUP_CONFIG;
    state.eclecticConfig = dataset.eclecticConfig || state.eclecticConfig || DEFAULT_ECLECTIC_CONFIG;
    state.bingoConfig = dataset.bingoConfig || state.bingoConfig || DEFAULT_BINGO_CONFIG;
    state.fixturesConfig = dataset.fixturesConfig || state.fixturesConfig || DEFAULT_FIXTURES_CONFIG;
    state.competitionsConfig = dataset.competitionsConfig || state.competitionsConfig || null;
    state.bonusConfig = dataset.bonusConfig || state.bonusConfig || DEFAULT_BONUS_CONFIG;
    state.latestWeek = state.weeksData.length;
    state.selectedWeek = state.latestWeek;
    state.leaderboardWeek = state.latestWeek;
    state.eclecticWeek = state.latestWeek;
    state.magic2sWeek = state.latestWeek;
    state.lastmanWeek = state.latestWeek;
    state.parbingoWeek = state.latestWeek;
    state.cupWeek = resolveDefaultCupWeek();

    processCompetitionEngine();
    updateHeaderMetadata();
    syncLastManSettingsControls();
    syncEclecticSettingsControls();
    syncBingoSettingsControls();

    elements.loadingState.style.display = 'none';
    elements.errorState.style.display = 'none';
    renderAllViews();
    applyTabVisibility();

    // Activate tab based on URL request or first visible tab in configured order
    const requestedTab = resolveRequestedTabFromUrl();
    if (requestedTab) {
      activateTab(requestedTab);
    } else {
      const ordered = getOrderedTabs();
      const isMobile = window.innerWidth <= 1024;
      const firstVis = ordered.find(t => isMobile ? !isTabHiddenOnMobile(t.id) : !isTabHiddenOnDesktop(t.id));
      if (firstVis) {
        activateTab(firstVis.id);
      }
    }
  }

  /**
   * Competition Calculation Engine
   * Chronologically simulates Week 1 to latestWeek, accumulating cuts and computing Stableford totals.
   */
  function processCompetitionEngine() {
    // Initialize member tracking map
    state.processedMembers.clear();
    state.weeklyResults.clear();

    const memberMap = new Map();
    state.members.forEach(m => {
      memberMap.set(m.memberId, {
        memberId: String(m.memberId),
        name: m.name,
        origHCI: round1(m.origHCI),
        inLeague: Boolean(m.inLeague),
        activeHCI: round1(m.origHCI),
        cumulativeCuts: 0.0,
        weeklyCuts: new Map(), // weekNum -> cut
        weeklyScores: new Map(), // weekNum -> stablefordTotal
        weeklyRounds: new Map(), // weekNum -> roundResult
        leagueScores: [] // All stableford scores achieved: { weekNum, points }
      });
    });

    // Chronological simulation week by week
    state.weeksData.forEach(weekObj => {
      const w = weekObj.weekNum;
      const weekRoundResults = [];

      // Create a lookup for week's scorecards
      const cardMap = new Map();
      weekObj.rounds.forEach(card => {
        cardMap.set(String(card.memberId), card);
      });

      memberMap.forEach((player, mId) => {
        // Player's active HCI entering Week w is origHCI + cumulativeCuts + active ad-hoc cut for Week w
        const adHocCut = getAdHocCutForPlayer(mId, w);
        const enteringHCI = round1(player.origHCI + player.cumulativeCuts + adHocCut);
        player.activeHCI = enteringHCI;

        const playingHcap = calculatePlayingHandicap(enteringHCI, state.course);

        if (cardMap.has(mId)) {
          const card = cardMap.get(mId);
          const grossScores = card.gross || [];
          const playedDay = card.day || (card.playedDay || '');

          // Compute 18-hole Stableford breakdown
          const holePoints = [];
          const holeStrokes = [];
          let grossTotal = 0;
          let stablefordTotal = 0;

          state.course.holes.forEach((hole, idx) => {
            const gross = grossScores[idx] !== undefined ? grossScores[idx] : 0;
            grossTotal += gross;

            // 1. WHS Stroke Allocation based on hole Stroke Index (SI):
            // Every player receives Math.floor(playingHcap / 18) strokes on ALL holes.
            // If playingHcap % 18 >= hole.si, the player receives 1 additional handicap stroke.
            const strokes = Math.floor(playingHcap / 18) + (playingHcap % 18 >= hole.si ? 1 : 0);
            holeStrokes.push(strokes);

            // 2. Stableford Points Formula: Par + Strokes - Gross + 2 (floored at 0 points):
            // - Net Par = 2 points
            // - Net Birdie = 3 points
            // - Net Eagle = 4 points
            // - Net Albatross / Hole-in-One = 5 points
            // - Net Bogey = 1 point
            // - Net Double Bogey or worse = 0 points
            let pts = 0;
            if (gross > 0) {
              pts = Math.max(0, hole.par + strokes - gross + 2);
            }
            holePoints.push(pts);
            stablefordTotal += pts;
          });

          // Countbacks
          const b9 = holePoints.slice(9, 18).reduce((a, b) => a + b, 0);
          const b6 = holePoints.slice(12, 18).reduce((a, b) => a + b, 0);
          const b3 = holePoints.slice(15, 18).reduce((a, b) => a + b, 0);
          const h18 = holePoints[17] || 0;

          // Cut calculation for Week w (ALWAYS uses base stablefordTotal, never bonus points)
          const cutVal = calculateCut(stablefordTotal, enteringHCI, state.cutsConfig);

          // Bonus points calculation for Week w (applied after cuts; applies to Stableford, Winter League & Cup)
          const bonusInfo = evaluateBonusRulesForRound(w, holePoints, state.course, state.bonusConfig);
          const bonusPoints = bonusInfo.bonusPoints;
          const totalWithBonus = stablefordTotal + bonusPoints;
          const holePointsWithBonus = holePoints.map((pt, idx) => pt + (bonusInfo.holeBonusPoints[idx] || 0));
          const b9WithBonus = holePointsWithBonus.slice(9, 18).reduce((a, b) => a + b, 0);
          const b6WithBonus = holePointsWithBonus.slice(12, 18).reduce((a, b) => a + b, 0);
          const b3WithBonus = holePointsWithBonus.slice(15, 18).reduce((a, b) => a + b, 0);
          const h18WithBonus = holePointsWithBonus[17] || 0;

          // Update player's cuts and scores
          player.weeklyCuts.set(w, cutVal);
          player.weeklyScores.set(w, stablefordTotal);
          player.cumulativeCuts = round1(player.cumulativeCuts + cutVal);

          if (player.inLeague) {
            player.leagueScores.push({
              weekNum: w,
              points: totalWithBonus,
              basePoints: stablefordTotal,
              bonusPoints: bonusPoints
            });
          }

          const roundResult = {
            memberId: mId,
            name: player.name,
            inLeague: player.inLeague,
            weekNum: w,
            enteringHCI: enteringHCI,
            playingHcap: playingHcap,
            playingHandicap: playingHcap,
            grossScores: grossScores,
            grossTotal: grossTotal,
            stablefordTotal: stablefordTotal,
            points: stablefordTotal,
            bonusPoints: bonusPoints,
            holeBonusPoints: bonusInfo.holeBonusPoints,
            bonusLabels: bonusInfo.activeLabels,
            totalWithBonus: totalWithBonus,
            b9: b9,
            b6: b6,
            b3: b3,
            h18: h18,
            b9WithBonus: b9WithBonus,
            b6WithBonus: b6WithBonus,
            b3WithBonus: b3WithBonus,
            h18WithBonus: h18WithBonus,
            holePoints: holePoints,
            holeStrokes: holeStrokes,
            cut: cutVal,
            adHocCut: adHocCut,
            prizeMoney: 0,
            magic2sPrize: 0,
            day: playedDay
          };

          player.weeklyRounds.set(w, roundResult);
          weekRoundResults.push(roundResult);

        } else {
          // Did not participate this week: active HCI carries forward unchanged
          player.weeklyCuts.set(w, null);
          player.weeklyScores.set(w, null);
        }
      });

      // Sort and assign ranks for this week's competition
      assignWeeklyRanks(weekRoundResults);
      state.weeklyResults.set(w, weekRoundResults);
    });

    state.processedMembers = memberMap;
    calculateMagic2sPots();
  }

  /**
   * Weekly Tiebreaker Engine & Weekend Sweep Payout (Driven by config/prizes.json)
   * 
   * Sorts players using Scottish Golf / CONGU countback hierarchy:
   * 1. Highest Stableford Total
   * 2. Highest Back 9 points (Holes 10-18)
   * 3. Highest Back 6 points (Holes 13-18)
   * 4. Highest Back 3 points (Holes 16-18)
   * 5. Highest Hole 18 points
   * 6. Alphabetical by player name
   * 
   * Prize Pot Allocation Rules:
   * - Total Pot = Number of Entrants * £2.00 entry fee
   * - 16+ Entrants: 1st (50%), 2nd (30%), 3rd (20%)
   * - 10-15 Entrants: 1st (65%), 2nd (35%)
   * - Under 10 Entrants: Winner takes 100%
   * - Dead Heats / Ties: Prize shares are pooled and split equally among tied players.
   */
  function assignWeeklyRanks(results) {
    const getTot = r => (r.totalWithBonus !== undefined ? r.totalWithBonus : r.stablefordTotal);
    const getB9 = r => (r.b9WithBonus !== undefined ? r.b9WithBonus : r.b9);
    const getB6 = r => (r.b6WithBonus !== undefined ? r.b6WithBonus : r.b6);
    const getB3 = r => (r.b3WithBonus !== undefined ? r.b3WithBonus : r.b3);
    const getH18 = r => (r.h18WithBonus !== undefined ? r.h18WithBonus : r.h18);

    results.sort((a, b) => {
      if (getTot(b) !== getTot(a)) return getTot(b) - getTot(a);
      if (getB9(b) !== getB9(a)) return getB9(b) - getB9(a);
      if (getB6(b) !== getB6(a)) return getB6(b) - getB6(a);
      if (getB3(b) !== getB3(a)) return getB3(b) - getB3(a);
      if (getH18(b) !== getH18(a)) return getH18(b) - getH18(a);
      return a.name.localeCompare(b.name);
    });

    // Weekend Sweep Prize Pot Rules (driven by state.prizesConfig):
    const sweepCfg = (state.prizesConfig && state.prizesConfig.sweep) ? state.prizesConfig.sweep : DEFAULT_PRIZES_CONFIG.sweep;
    const sweepFee = (sweepCfg && typeof sweepCfg.entryFee === 'number') ? sweepCfg.entryFee : 2.00;
    const entrantsCount = results.length;
    const totalPot = entrantsCount * sweepFee;

    let prizePcts = [];
    const tiers = (sweepCfg && Array.isArray(sweepCfg.tiers)) ? sweepCfg.tiers : [
      { minEntrants: 16, shares: [0.50, 0.30, 0.20] },
      { minEntrants: 10, shares: [0.65, 0.35] }
    ];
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
        getTot(results[j]) === getTot(results[i]) &&
        getB9(results[j]) === getB9(results[i]) &&
        getB6(results[j]) === getB6(results[i]) &&
        getB3(results[j]) === getB3(results[i]) &&
        getH18(results[j]) === getH18(results[i])
      ) {
        j++;
      }

      const tiedGroupSize = j - i;
      const rankStr = tiedGroupSize > 1 ? `T${i + 1}` : `${i + 1}`;

      // Calculate share of prize pool for this tied group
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

  /**
   * Main Season Leaderboard Engine (Winter League)
   * 
   * How Winter League Scoring Works:
   * 1. Eligibility:
   *    - Only registered Winter League members (inLeague === true) are included.
   * 2. Historical & Point-in-Time Standings:
   *    - Supports an optional `asOfWeek` parameter (1 to 20). When provided, only rounds
   *      played on or before that week number are evaluated, allowing users to step backward
   *      through the season to inspect historical standings after any given round.
   * 3. Best 10 Counting Scores System:
   *    - For each member, all eligible rounds up to `asOfWeek` are gathered and sorted
   *      in descending order of Stableford points.
   *    - The top 10 scores are selected (or all played scores if fewer than 10 rounds played).
   *    - Total points = sum of these top 10 counting scores.
   * 4. Active Handicap Index at target week:
   *    - Sums all weekly cuts and adjustments applied from Week 1 up to `asOfWeek`,
   *      adding them to the player's starting handicap index (origHCI).
   * 5. Sorting & Tiebreaker Cascade:
   *    - Players with at least 1 round played always place above players with 0 rounds.
   *    - Primary Sort: Highest Best 10 Total points.
   *    - Tiebreaker Cascade: If Totals are equal, the player with the higher individual
   *      best score wins. If still tied, compare 2nd best, then 3rd best, ..., down to 10th best.
   *    - Alphabetical by surname if completely identical across all 10 scores.
   * 6. Rank Assignment:
   *    - "T" prefix (e.g. T1, T2) is assigned ONLY when two or more players have identical
   *      totals AND identical scores across all 10 positions.
   * 
   * @param {number|null} asOfWeek - Week number to compute standings up to (defaults to active week)
   * @returns {Array<Object>} Sorted list of league players with ranks, totals, and best 10 scores
   */
  function getPreparedLeaderboard(asOfWeek) {
    // Determine target week: user-selected historical week, or the latest available week
    const targetWeek = asOfWeek !== undefined && asOfWeek !== null
      ? parseInt(asOfWeek, 10)
      : (state.leaderboardWeek || state.latestWeek);

    const leaguePlayers = [];

    // Step 1: Process each registered Winter League player
    state.processedMembers.forEach(player => {
      // Exclude open club members who have not joined the Winter League
      if (!player.inLeague) return;

      // Filter played rounds up to target historical week
      const eligibleScores = player.leagueScores.filter(s => s.weekNum <= targetWeek);
      const roundsCount = eligibleScores.length;

      // Sort scores descending (highest points first), breaking ties by earlier week number
      const sortedScores = [...eligibleScores].sort((a, b) => b.points - a.points || a.weekNum - b.weekNum);

      // Extract the top 10 counting scores (or all played rounds if < 10)
      const best10 = sortedScores.slice(0, 10);

      // Total points is the sum of the best 10 scores; null if 0 rounds played
      const totalScore = roundsCount > 0 ? best10.reduce((sum, s) => sum + s.points, 0) : null;

      // Accumulate handicap cuts received prior to targetWeek for entering handicap
      let enteringCuts = 0;
      for (let w = 1; w < targetWeek; w++) {
        const c = player.weeklyCuts.get(w);
        if (c !== null && c !== undefined) {
          enteringCuts += c;
        }
      }
      enteringCuts = round1(enteringCuts);
      const adHocEntering = getAdHocCutForPlayer(player.memberId, targetWeek);
      const enteringHCI = round1(player.origHCI + enteringCuts + adHocEntering);

      // Total cuts through targetWeek (for display in Total Cuts column and new HCI)
      let cumCuts = enteringCuts;
      const thisCut = player.weeklyCuts.get(targetWeek);
      if (thisCut !== null && thisCut !== undefined) {
        cumCuts = round1(cumCuts + thisCut);
      }
      const nextWeek = targetWeek + 1;
      const adHocTarget = getAdHocCutForPlayer(player.memberId, targetWeek);
      const adHocNext = getAdHocCutForPlayer(player.memberId, nextWeek);
      const effectiveAdHoc = (targetWeek >= 20)
        ? adHocTarget
        : (adHocNext !== 0 ? adHocNext : adHocTarget);
      const totalCutsCombined = round1(cumCuts + effectiveAdHoc);
      const currentHCI = round1(player.origHCI + totalCutsCombined);

      // Playing strokes for new HCI (new HCI rounded for next week)
      const roundAtWeek = player.weeklyRounds ? player.weeklyRounds.get(targetWeek) : null;
      const enteringStrokes = roundAtWeek
        ? roundAtWeek.playingHcap
        : calculatePlayingHandicap(enteringHCI, state.course);
      const playingStrokes = calculatePlayingHandicap(currentHCI, state.course);

      // Total points across all rounds played up to targetWeek
      const allPointsSum = eligibleScores.reduce((sum, s) => sum + s.points, 0);

      // Average score on winter league: sum of all rounds played / rounds played
      const avgScore = roundsCount > 0
        ? (allPointsSum / roundsCount).toFixed(1)
        : '-';

      // Best 10 counting average
      const countingAvg = (roundsCount > 0 && totalScore !== null && best10.length > 0)
        ? (totalScore / best10.length).toFixed(1)
        : '-';

      // Accumulate sweep and magic 2s prize money won up to targetWeek
      let sweepMoney = 0;
      let magic2sMoney = 0;
      if (player.weeklyRounds) {
        player.weeklyRounds.forEach((r, w) => {
          if (w <= targetWeek && r) {
            if (typeof r.prizeMoney === 'number') sweepMoney += r.prizeMoney;
            if (typeof r.magic2sPrize === 'number') magic2sMoney += r.magic2sPrize;
          }
        });
      }
      sweepMoney = Math.round(sweepMoney * 100) / 100;
      magic2sMoney = Math.round(magic2sMoney * 100) / 100;
      const totalMoneyWon = Math.round((sweepMoney + magic2sMoney) * 100) / 100;

      leaguePlayers.push({
        memberId: player.memberId,
        name: player.name,
        surname: getSurname(player.name),
        origHCI: player.origHCI,
        totalCuts: totalCutsCombined,
        enteringHCI: enteringHCI,
        currentHCI: currentHCI,
        newHCI: currentHCI,
        adHocCut: effectiveAdHoc,
        playingStrokes: playingStrokes,
        enteringStrokes: enteringStrokes,
        rounds: roundsCount,
        total: totalScore,
        avgScore: avgScore,
        allPointsSum: allPointsSum,
        countingAvg: countingAvg,
        overallAvg: avgScore,
        sweepMoney: sweepMoney,
        magic2sMoney: magic2sMoney,
        totalMoneyWon: totalMoneyWon,
        best10: best10,
        allScores: sortedScores
      });
    });

    // Step 2: Leaderboard Sorting Cascade
    leaguePlayers.sort((a, b) => {
      // Rule 1: Active players (rounds > 0) place ahead of 0-round players
      if (a.rounds > 0 && b.rounds === 0) return -1;
      if (a.rounds === 0 && b.rounds > 0) return 1;

      // Rule 2: If both have 0 rounds, sort alphabetically by surname
      if (a.rounds === 0 && b.rounds === 0) {
        return a.surname.localeCompare(b.surname) || a.name.localeCompare(b.name);
      }

      // Rule 3: Primary ranking by Total Stableford Points (descending)
      if (b.total !== a.total) {
        return b.total - a.total;
      }

      // Rule 4: Tiebreaker Cascade — compare best score, then 2nd best, ..., down to 10th best
      for (let k = 0; k < 10; k++) {
        const valA = a.best10[k] !== undefined ? a.best10[k].points : -1;
        const valB = b.best10[k] !== undefined ? b.best10[k].points : -1;
        if (valB !== valA) {
          return valB - valA; // Higher individual score wins the tiebreaker
        }
      }

      // Rule 5: Fallback alphabetical sort if all 10 counting scores are identical
      return a.surname.localeCompare(b.surname) || a.name.localeCompare(b.name);
    });

    // Step 3: Assign Positions (e.g. 1, 2, T3)
    const activeGroup = leaguePlayers.filter(p => p.rounds > 0);
    const zeroGroup = leaguePlayers.filter(p => p.rounds === 0);

    let i = 0;
    while (i < activeGroup.length) {
      let j = i + 1;
      // Group players who share identical totals AND identical 10-score profiles
      while (
        j < activeGroup.length &&
        activeGroup[j].total === activeGroup[i].total &&
        isAll10Identical(activeGroup[j].best10, activeGroup[i].best10)
      ) {
        j++;
      }

      const tiedGroupSize = j - i;
      const rankStr = tiedGroupSize > 1 ? `T${i + 1}` : `${i + 1}`;
      for (let k = i; k < j; k++) {
        activeGroup[k].pos = rankStr;
        activeGroup[k].numericRank = i + 1;
      }
      i = j;
    }

    // Unplayed members receive a dash position
    zeroGroup.forEach(p => {
      p.pos = '-';
      p.numericRank = 9999;
    });

    return [...activeGroup, ...zeroGroup];
  }

  function isAll10Identical(arrA, arrB) {
    for (let k = 0; k < 10; k++) {
      const aVal = arrA[k] !== undefined ? arrA[k].points : null;
      const bVal = arrB[k] !== undefined ? arrB[k].points : null;
      if (aVal !== bVal) return false;
    }
    return true;
  }

  /**
   * Update Header Metadata
   */
  function updateHeaderMetadata() {
    if (state.course) {
      if (elements.metaPar) elements.metaPar.textContent = state.course.par;
      if (elements.metaStrokeLimit) elements.metaStrokeLimit.textContent = state.course.strokeLimit;
    }
    if (elements.metaLatestWeek) {
      if (state.latestWeek > 0) {
        elements.metaLatestWeek.textContent = `Week ${state.latestWeek}`;
      } else {
        elements.metaLatestWeek.textContent = 'Pre-season';
      }
    }
  }

  /**
   * Render All Views
   */
  function renderAllViews() {
    populateLeaderboardWeekSelector();
    renderLeaderboardView();
    populateWeekSelector();
    renderWeeklyView();
    populateEclecticWeekSelector();
    renderEclecticView();
    populateMagic2sWeekSelector();
    renderMagic2sView();
    populateLastManWeekSelector();
    renderLastManView();
    populateParBingoWeekSelector();
    renderParBingoView();
    calculateCupCompetition();
    populateCupWeekSelector();
    renderCupView();
    renderStatsView();
    renderFixturesView();
  }

  /**
   * Populate Winter League Week Dropdown and sync Prev/Next buttons
   */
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
      if (w.weekNum === currentWeek) {
        opt.selected = true;
      }
      elements.leaderboardWeekSelect.appendChild(opt);
    });

    updateLeaderboardNavButtons();
  }

  function updateLeaderboardNavButtons() {
    const currentWeek = state.leaderboardWeek || state.latestWeek;
    if (elements.btnLeaderboardPrev) {
      elements.btnLeaderboardPrev.disabled = currentWeek <= 1;
    }
    if (elements.btnLeaderboardNext) {
      elements.btnLeaderboardNext.disabled = currentWeek >= state.latestWeek;
    }
    if (elements.leaderboardWeekSelect && elements.leaderboardWeekSelect.value !== String(currentWeek)) {
      elements.leaderboardWeekSelect.value = String(currentWeek);
    }
  }

  /**
   * Heatmap color class resolver for Winter League counting scores (1 to 10):
   * - Vivid Green: 37+ (with 40+ as deep emerald)
   * - Medium Green: 34 - 36
   * - Lighter Green around 33: 31 - 33
   * - Yellows to 27: 28 - 30 (soft yellow) and 27 (vibrant yellow)
   * - Reds for scores below that: 24 - 26 (soft red) and < 24 (deep red)
   * 
   * @param {number} points - Stableford points
   * @returns {string} CSS class name
   */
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

  function updateLeaderboardScoreModeUI() {
    const chk = document.getElementById('leaderboard-score-mode');
    const txt = document.getElementById('leaderboard-score-mode-text');
    const lbl = document.getElementById('lbl-leaderboard-score-mode');

    if (state.leaderboardScoreMode === 'gross') {
      if (chk) { chk.checked = true; chk.indeterminate = false; }
      if (txt) txt.textContent = '🏌️ Gross';
      if (lbl) lbl.title = 'Showing best 10 gross scores (Click for Nett)';
    } else if (state.leaderboardScoreMode === 'nett') {
      if (chk) { chk.checked = false; chk.indeterminate = true; }
      if (txt) txt.textContent = '🎯 Nett';
      if (lbl) lbl.title = 'Showing best 10 nett scores (Click for Par 3)';
    } else if (state.leaderboardScoreMode === 'par3') {
      if (chk) { chk.checked = false; chk.indeterminate = true; }
      if (txt) txt.textContent = '⛳ Par 3';
      if (lbl) lbl.title = 'Showing best 10 Par 3 Stableford scores (Click for Stableford)';
    } else {
      state.leaderboardScoreMode = 'points';
      if (chk) { chk.checked = false; chk.indeterminate = false; }
      if (txt) txt.textContent = '⭐ Stableford';
      if (lbl) lbl.title = 'Showing best 10 Stableford scores (Click for Gross)';
    }
  }

  function cycleLeaderboardScoreMode() {
    if (state.leaderboardScoreMode === 'points') {
      state.leaderboardScoreMode = 'gross';
    } else if (state.leaderboardScoreMode === 'gross') {
      state.leaderboardScoreMode = 'nett';
    } else if (state.leaderboardScoreMode === 'nett') {
      state.leaderboardScoreMode = 'par3';
    } else {
      state.leaderboardScoreMode = 'points';
    }
    state.leaderboardSortCol = 'total';
    state.leaderboardSortDir = (state.leaderboardScoreMode === 'gross' || state.leaderboardScoreMode === 'nett') ? 'asc' : 'desc';
    updateLeaderboardScoreModeUI();
    renderLeaderboardView();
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

  function getLeaderboardModeMetrics(p, member, asOfWeek, mode) {
    if (mode === 'points') {
      return {
        best10: p.best10,
        total: p.total,
        avgScore: p.avgScore,
        allSum: p.allPointsSum,
        countingAvg: p.countingAvg,
        roundsCount: p.rounds
      };
    }

    const scores = [];
    if (member && member.weeklyRounds) {
      member.weeklyRounds.forEach((r, w) => {
        if (w > asOfWeek || !r) return;
        if (mode === 'gross' || mode === 'nett') {
          const valid = r.grossScores && r.grossScores.length >= 18 && !r.grossScores.some(g => !g || g <= 0);
          if (!valid) return;
          const val = mode === 'gross' ? r.grossTotal : (r.grossTotal - (r.playingHcap || 0));
          scores.push({ weekNum: w, points: val });
        } else if (mode === 'par3') {
          if (!r.holePoints || r.holePoints.length < 18) return;
          let sum = 0;
          for (let h = 0; h < 18; h++) {
            const hole = (state.course && state.course.holes) ? state.course.holes[h] : null;
            if (hole && Number(hole.par) === 3) {
              sum += Number(r.holePoints[h]) || 0;
            }
          }
          scores.push({ weekNum: w, points: sum });
        }
      });
    }

    const isLowBest = (mode === 'gross' || mode === 'nett');
    scores.sort((a, b) => (isLowBest ? (a.points - b.points) : (b.points - a.points)) || (a.weekNum - b.weekNum));
    const best10 = scores.slice(0, 10);
    const roundsCount = scores.length;
    const total = roundsCount > 0 ? best10.reduce((sum, s) => sum + s.points, 0) : null;
    const allSum = scores.reduce((sum, s) => sum + s.points, 0);
    const avgScore = roundsCount > 0 ? (allSum / roundsCount).toFixed(1) : '-';
    const countingAvg = (roundsCount > 0 && total !== null && best10.length > 0)
      ? (total / best10.length).toFixed(1)
      : '-';

    return { best10, total, avgScore, allSum, countingAvg, roundsCount };
  }

  /**
   * View 1: Main Season Leaderboard Renderer
   * Computes standings as of the active state.leaderboardWeek
   */
  function renderLeaderboardView() {
    updateLeaderboardScoreModeUI();
    const asOfWeek = state.leaderboardWeek || state.latestWeek;
    const mode = state.leaderboardScoreMode || 'points';
    const list = getPreparedLeaderboard(asOfWeek);
    const query = (elements.leaderboardSearch ? elements.leaderboardSearch.value : '').trim().toLowerCase();

    // Update total column header label for active mode
    const totalTh = document.querySelector('#leaderboard-table th.total-score-col');
    if (totalTh) {
      const full = totalTh.querySelector('.th-full');
      const short = totalTh.querySelector('.th-short');
      const labels = {
        points: ['TOT', 'TOT', 'Click to sort by Total Stableford Score'],
        gross: ['GROSS', 'GROSS', 'Click to sort by Best 10 Gross Total'],
        nett: ['NETT', 'NETT', 'Click to sort by Best 10 Nett Total'],
        par3: ['PAR 3', 'PAR 3', 'Click to sort by Best 10 Par 3 Stableford Total']
      };
      const [lblFull, lblShort, title] = labels[mode] || labels.points;
      if (full) full.textContent = lblFull;
      if (short) short.textContent = lblShort;
      totalTh.title = title;
    }

    let filtered = query
      ? list.filter(p => p.name.toLowerCase().includes(query))
      : list.slice();

    filtered.forEach(p => {
      p._modeMetrics = getLeaderboardModeMetrics(p, state.processedMembers.get(p.memberId), asOfWeek, mode);
    });

    // Apply interactive column sort if user has clicked a sortable header
    if (state.leaderboardSortCol) {
      const col = state.leaderboardSortCol;
      const isDesc = state.leaderboardSortDir === 'desc';

      filtered.sort((a, b) => {
        let diff = 0;
        if (col === 'pos') {
          // Unplayed / unranked members are pushed to bottom in both sort directions
          const aUnplayed = a.numericRank >= 9999;
          const bUnplayed = b.numericRank >= 9999;
          if (aUnplayed && !bUnplayed) return 1;
          if (!aUnplayed && bUnplayed) return -1;
          if (aUnplayed && bUnplayed) return 0;
          diff = isDesc ? (b.numericRank - a.numericRank) : (a.numericRank - b.numericRank);
        } else if (col === 'cut') {
          diff = isDesc ? (b.totalCuts - a.totalCuts) : (a.totalCuts - b.totalCuts);
        } else if (col === 'round') {
          diff = isDesc ? (b.rounds - a.rounds) : (a.rounds - b.rounds);
        } else if (col === 'total') {
          const aTot = a._modeMetrics.total;
          const bTot = b._modeMetrics.total;
          if (aTot === null && bTot === null) return a.numericRank - b.numericRank;
          if (aTot === null) return 1;
          if (bTot === null) return -1;
          if (mode === 'gross' || mode === 'nett') {
            const aCnt = a._modeMetrics.best10.length;
            const bCnt = b._modeMetrics.best10.length;
            if (aCnt !== bCnt) return isDesc ? (aCnt - bCnt) : (bCnt - aCnt);
          }
          diff = isDesc ? (bTot - aTot) : (aTot - bTot);
        } else if (col === 'avg') {
          const aAvg = a._modeMetrics.avgScore !== '-' ? parseFloat(a._modeMetrics.avgScore) : null;
          const bAvg = b._modeMetrics.avgScore !== '-' ? parseFloat(b._modeMetrics.avgScore) : null;
          if (aAvg === null && bAvg === null) return a.numericRank - b.numericRank;
          if (aAvg === null) return 1;
          if (bAvg === null) return -1;
          diff = isDesc ? (bAvg - aAvg) : (aAvg - bAvg);
        } else if (col === 'money') {
          const aMoney = a.totalMoneyWon || 0;
          const bMoney = b.totalMoneyWon || 0;
          diff = isDesc ? (bMoney - aMoney) : (aMoney - bMoney);
        }

        // Secondary tiebreaker: position in standings
        if (diff !== 0) return diff;
        return a.numericRank - b.numericRank;
      });
    }

    // Synchronize sort indicators on table headers
    const sortThs = document.querySelectorAll('#leaderboard-table th.sortable-th');
    sortThs.forEach(th => {
      const col = th.getAttribute('data-sort');
      const icon = th.querySelector('.sort-icon');
      if (state.leaderboardSortCol === col) {
        th.classList.add('sort-active');
        if (icon) {
          icon.textContent = state.leaderboardSortDir === 'desc' ? ' ▼' : ' ▲';
        }
      } else {
        th.classList.remove('sort-active');
        if (icon) {
          icon.textContent = '';
        }
      }
    });

    // Subtitle indicator from tabs.json configuration
    if (elements.leaderboardSubtitle) {
      const resolved = getResolvedTabInfoText('tab-leaderboard', { weekNum: asOfWeek });
      elements.leaderboardSubtitle.innerHTML = formatInfoTextHtml(resolved);
    }

    // Keep nav buttons & select synchronized
    updateLeaderboardNavButtons();

    // Previous week rank lookup for movement indicator
    let prevRankMap = null;
    if (asOfWeek > 1) {
      const prevList = getPreparedLeaderboard(asOfWeek - 1);
      prevRankMap = new Map(prevList.map(p => [p.memberId, p.numericRank]));
    }

    // Render Table Rows
    const maxSeasonWeeks = (state.fixturesConfig && (state.fixturesConfig.totalWeeks || (state.fixturesConfig.fixtures && state.fixturesConfig.fixtures.length))) || 20;
    const isLastWeek = asOfWeek >= maxSeasonWeeks;

    elements.leaderboardTbody.innerHTML = '';
    if (filtered.length === 0) {
      elements.leaderboardTbody.innerHTML = `
        <tr>
          <td colspan="17" class="empty-state">No matching league participants found.</td>
        </tr>
      `;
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

      let rankTitle = `Position: ${p.pos}`;
      let rankChangeHtml = '';
      if (prevRankMap && p.numericRank < 9999) {
        const prevRank = prevRankMap.get(p.memberId);
        if (prevRank !== undefined && prevRank < 9999) {
          const diff = prevRank - p.numericRank;
          if (diff > 0) {
            rankTitle += ` (▲ Up ${diff} place${diff > 1 ? 's' : ''} from Week ${asOfWeek - 1})`;
            rankChangeHtml = ` <span class="rank-change-chip rank-change-up" title="Up ${diff} place${diff > 1 ? 's' : ''} from Week ${asOfWeek - 1}">▲${diff}</span>`;
          } else if (diff < 0) {
            const absDiff = Math.abs(diff);
            rankTitle += ` (▼ Down ${absDiff} place${absDiff > 1 ? 's' : ''} from Week ${asOfWeek - 1})`;
            rankChangeHtml = ` <span class="rank-change-chip rank-change-down" title="Down ${absDiff} place${absDiff > 1 ? 's' : ''} from Week ${asOfWeek - 1}">▼${absDiff}</span>`;
          } else {
            rankTitle += ` (Unchanged from Week ${asOfWeek - 1})`;
          }
        } else {
          rankTitle += ` (New entrant in Week ${asOfWeek})`;
        }
      }

      const totalCutsHtml = p.totalCuts < 0
        ? `<span class="cut-val">${p.totalCuts.toFixed(1)}</span>`
        : (p.totalCuts > 0
            ? `<span class="increase-val">+${p.totalCuts.toFixed(1)}</span>`
            : `<span class="no-cut">0.0</span>`);

      const m = p._modeMetrics;
      const unitLabel = mode === 'points' ? 'pts' : (mode === 'par3' ? 'Par 3 pts' : (mode === 'gross' ? 'gross' : 'nett'));

      // 10 counting scores (rendered as color-coded heatmap chips)
      let scoresHtml = '';
      for (let k = 0; k < 10; k++) {
        const s = m.best10[k];
        if (s !== undefined) {
          const hmClass = getLeaderboardChipHeatmapClass(s.points, mode);
          const bonusNote = (mode === 'points' && s.bonusPoints > 0)
            ? ` (${s.basePoints} + ${s.bonusPoints} bonus)`
            : '';
          scoresHtml += `<td class="text-center score-col"><span class="score-chip ${hmClass}" title="Week ${s.weekNum}: ${s.points} ${unitLabel}${bonusNote}">${s.points}</span></td>`;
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
      tr.title = `${rankTitle} • Click to view counting scores & scoring breakdown`;
      tr.innerHTML = `
        <td class="text-center"><span class="rank-badge ${rankClass}" title="${escapeHtml(rankTitle)}">${p.pos}</span></td>
        <td class="sticky-col-name player-name-cell">${escapeHtml(p.name)} <span class="player-hci">${formatPlayerHci(p.currentHCI, p.playingStrokes)}</span>${rankChangeHtml}</td>
        <td class="text-center total-cut-cell">${totalCutsHtml}</td>
        <td class="text-center rounds-col">${p.rounds}</td>
        <td class="text-center avg-col col-desktop-only" title="${escapeHtml(avgTip)}">${avgDisplay}</td>
        <td class="text-center money-col col-desktop-only" title="${escapeHtml(moneyTip)}">${moneyDisplay}</td>
        <td class="text-center total-score-cell">${m.total !== null ? m.total : '-'}</td>
        ${scoresHtml}
      `;

      tr.addEventListener('click', () => {
        toggleLeaderboardAccordion(tr, p);
      });

      elements.leaderboardTbody.appendChild(tr);
    });
  }

  /**
   * Populate Week Dropdown
   */
  function populateWeekSelector() {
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
      if (w.weekNum === state.selectedWeek) {
        opt.selected = true;
      }
      elements.weekSelect.appendChild(opt);
    });

    updateWeeklyNavButtons();
  }

  function updateWeeklyNavButtons() {
    const currentWeek = state.selectedWeek || state.latestWeek;
    if (elements.btnWeeklyPrev) {
      elements.btnWeeklyPrev.disabled = currentWeek <= 1;
    }
    if (elements.btnWeeklyNext) {
      elements.btnWeeklyNext.disabled = currentWeek >= state.latestWeek;
    }
    if (elements.weekSelect && elements.weekSelect.value !== String(currentWeek)) {
      elements.weekSelect.value = String(currentWeek);
    }
  }

  function updateWeeklyLeagueFilterUI() {
    const chk = elements.weeklyHideNonLeague;
    const txt = document.getElementById('weekly-league-filter-text');
    const lbl = document.getElementById('lbl-weekly-league-filter');
    if (!chk) return;

    if (state.weeklyLeagueFilter === 'league') {
      chk.checked = true;
      chk.indeterminate = false;
      if (txt) txt.textContent = '🏆 League Only';
      if (lbl) lbl.title = 'Showing league members only (Click for Non League)';
    } else if (state.weeklyLeagueFilter === 'non-league') {
      chk.checked = false;
      chk.indeterminate = true;
      if (txt) txt.textContent = '👤 Non League';
      if (lbl) lbl.title = 'Showing non-league players only (Click to show All Players)';
    } else {
      state.weeklyLeagueFilter = 'all';
      chk.checked = false;
      chk.indeterminate = false;
      if (txt) txt.textContent = '👥 All Players';
      if (lbl) lbl.title = 'Showing all players (Click for League Only)';
    }
  }

  function cycleWeeklyLeagueFilter() {
    if (state.weeklyLeagueFilter === 'all') {
      state.weeklyLeagueFilter = 'league';
    } else if (state.weeklyLeagueFilter === 'league') {
      state.weeklyLeagueFilter = 'non-league';
    } else {
      state.weeklyLeagueFilter = 'all';
    }
    updateWeeklyLeagueFilterUI();
    renderWeeklyView();
  }

  function updateWeeklyScoreModeUI() {
    const chk = elements.weeklyShowGross;
    const txt = document.getElementById('weekly-score-mode-text');
    const lbl = document.getElementById('lbl-weekly-score-mode');
    if (!chk) return;

    if (state.weeklyScoreMode === 'gross') {
      chk.checked = true;
      chk.indeterminate = false;
      if (txt) txt.textContent = '🏌️ Gross';
      if (lbl) lbl.title = 'Showing gross scores (Click for Nett)';
    } else if (state.weeklyScoreMode === 'nett') {
      chk.checked = false;
      chk.indeterminate = true;
      if (txt) txt.textContent = '🎯 Nett';
      if (lbl) lbl.title = 'Showing nett scores (Click for Par 3)';
    } else if (state.weeklyScoreMode === 'par3') {
      chk.checked = false;
      chk.indeterminate = true;
      if (txt) txt.textContent = '⛳ Par 3';
      if (lbl) lbl.title = 'Showing Par 3 Stableford points (Click for Stableford)';
    } else {
      state.weeklyScoreMode = 'points';
      chk.checked = false;
      chk.indeterminate = false;
      if (txt) txt.textContent = '⭐ Stableford';
      if (lbl) lbl.title = 'Showing Stableford points (Click for Gross)';
    }
  }

  function cycleWeeklyScoreMode() {
    if (state.weeklyScoreMode === 'points') {
      state.weeklyScoreMode = 'gross';
    } else if (state.weeklyScoreMode === 'gross') {
      state.weeklyScoreMode = 'nett';
    } else if (state.weeklyScoreMode === 'nett') {
      state.weeklyScoreMode = 'par3';
    } else {
      state.weeklyScoreMode = 'points';
    }
    state.weeklySortCol = 'total';
    state.weeklySortDir = (state.weeklyScoreMode === 'gross' || state.weeklyScoreMode === 'nett') ? 'asc' : 'desc';
    updateWeeklyScoreModeUI();
    renderWeeklyView();
  }

  /**
   * View 2: Weekly Competition Renderer
   */
  function renderWeeklyView() {
    updateWeeklyNavButtons();
    updateWeeklyLeagueFilterUI();
    updateWeeklyScoreModeUI();

    const weekNum = parseInt(state.selectedWeek, 10);
    const results = state.weeklyResults.get(weekNum) || [];
    const query = (elements.weeklySearch.value || '').trim().toLowerCase();
    const mode = state.weeklyScoreMode || 'points';

    // Toggle total column header text between Total, Gross, and Nett
    const totalTh = document.querySelector('#weekly-table th.total-score-col');
    if (totalTh) {
      const totalLabel = totalTh.querySelector('.th-label');
      const setTotalHeader = (label, title) => {
        if (totalLabel) totalLabel.textContent = label;
        else totalTh.textContent = label;
        totalTh.title = title;
      };
      if (mode === 'gross') {
        setTotalHeader('GROSS', 'Total Gross score for 18 holes');
      } else if (mode === 'nett') {
        setTotalHeader('NETT', 'Total Nett score for 18 holes (Gross - Playing Handicap)');
      } else if (mode === 'par3') {
        setTotalHeader('PAR 3', 'Total Stableford points on Par 3 holes');
      } else {
        setTotalHeader('TOT', 'Total Stableford points');
      }
    }

    const isPar3Hole = (holeIdx) => {
      const hole = (state.course && state.course.holes) ? state.course.holes[holeIdx] : null;
      return hole && Number(hole.par) === 3;
    };

    const getPar3PointsTotal = (r) => {
      if (!r.holePoints || r.holePoints.length < 18) return null;
      let sum = 0;
      for (let h = 0; h < 18; h++) {
        if (isPar3Hole(h)) {
          sum += Number(r.holePoints[h]) || 0;
        }
      }
      return sum;
    };

    // Update hole column header titles & Par 3 dimming
    const holeThs = document.querySelectorAll('#weekly-table th.hole-col');
    holeThs.forEach((th, idx) => {
      const hNum = idx + 1;
      const par3 = isPar3Hole(idx);
      th.classList.toggle('hole-dimmed', mode === 'par3' && !par3);
      if (mode === 'gross') {
        th.title = `Hole ${hNum} gross score`;
      } else if (mode === 'nett') {
        th.title = `Hole ${hNum} nett score`;
      } else if (mode === 'par3') {
        th.title = par3 ? `Hole ${hNum} (Par 3) points` : `Hole ${hNum} (not Par 3)`;
      } else {
        th.title = `Hole ${hNum} points`;
      }
    });

    // Subtitle indicator from tabs.json configuration (+ active bonus rule notice if applicable)
    const activeWeekBonusRules = getActiveBonusRulesForWeek(weekNum, state.bonusConfig);
    const hasWeekBonus = mode === 'points' && (activeWeekBonusRules.length > 0 || results.some(r => (r.bonusPoints || 0) > 0));
    const weeklyTableEl = document.getElementById('weekly-table');
    if (weeklyTableEl) {
      weeklyTableEl.classList.toggle('has-week-bonus', hasWeekBonus);
    }

    if (elements.weeklySubtitle) {
      let resolvedSubtitle = getResolvedTabInfoText('tab-weekly', { weekNum, results });
      if (activeWeekBonusRules.length > 0) {
        const labels = activeWeekBonusRules.map(r => {
          if (!r.label) return '';
          if (String(r.type || '').toLowerCase() === 'double_magic2s') {
            const m2Cfg = state.magic2sConfig || DEFAULT_MAGIC2S_CONFIG;
            const drawn = (m2Cfg && m2Cfg.weeks && Array.isArray(m2Cfg.weeks[String(weekNum)]))
              ? m2Cfg.weeks[String(weekNum)].filter(n => Number(n) > 0)
              : [];
            if (drawn.length > 0) {
              return `${r.label} (Holes ${drawn.join(', ')})`;
            }
          }
          return r.label;
        }).filter(Boolean).join(', ');
        if (labels) {
          resolvedSubtitle += ` • 🌟 Bonus: ${labels}`;
        }
      }
      elements.weeklySubtitle.innerHTML = formatInfoTextHtml(resolvedSubtitle);
    }

    let filtered = results;
    if (state.weeklyLeagueFilter === 'league') {
      filtered = filtered.filter(r => r.inLeague);
    } else if (state.weeklyLeagueFilter === 'non-league') {
      filtered = filtered.filter(r => !r.inLeague);
    }
    if (query) {
      filtered = filtered.filter(r => r.name.toLowerCase().includes(query));
    }

    const getWeeklyCutDetails = (r) => {
      const weeklyPerfCut = typeof r.cut === 'number' ? r.cut : 0;
      let adHocCut = 0;
      if (typeof getAdHocCutForPlayer === 'function' && r.memberId) {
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
    };

    const getWeeklyTotalSortVal = (r) => {
      if (mode === 'gross' || mode === 'nett') {
        const hasIncomplete = !r.grossScores || r.grossScores.length < 18 || r.grossScores.some(g => !g || g <= 0);
        if (hasIncomplete) return null;
        return mode === 'gross' ? r.grossTotal : (r.grossTotal - (r.playingHcap || 0));
      }
      if (mode === 'par3') {
        return getPar3PointsTotal(r);
      }
      if (r.totalWithBonus !== undefined && r.totalWithBonus !== null) return r.totalWithBonus;
      return (r.stablefordTotal !== undefined && r.stablefordTotal !== null) ? r.stablefordTotal : null;
    };

    // Sort filtered weekly results if a column sort is active
    if (state.weeklySortCol) {
      const col = state.weeklySortCol;
      const dir = state.weeklySortDir === 'asc' ? 1 : -1;

      filtered = [...filtered].sort((a, b) => {
        if (col === 'pos') {
          const rankA = a.numericRank || 99999;
          const rankB = b.numericRank || 99999;
          if (rankA !== rankB) return (rankA - rankB) * dir;
          return a.name.localeCompare(b.name);
        }
        if (col === 'pts') {
          const ptsA = a.stablefordTotal !== undefined ? a.stablefordTotal : null;
          const ptsB = b.stablefordTotal !== undefined ? b.stablefordTotal : null;
          if (ptsA === null && ptsB === null) return (a.numericRank || 99999) - (b.numericRank || 99999);
          if (ptsA === null) return 1;
          if (ptsB === null) return -1;
          if (ptsA !== ptsB) return (ptsA - ptsB) * dir;
          return (a.numericRank || 99999) - (b.numericRank || 99999);
        }
        if (col === 'bonus') {
          const bnsA = a.bonusPoints || 0;
          const bnsB = b.bonusPoints || 0;
          if (bnsA !== bnsB) return (bnsA - bnsB) * dir;
          return (a.numericRank || 99999) - (b.numericRank || 99999);
        }
        if (col === 'total') {
          const valA = getWeeklyTotalSortVal(a);
          const valB = getWeeklyTotalSortVal(b);
          if (valA === null && valB === null) return (a.numericRank || 99999) - (b.numericRank || 99999);
          if (valA === null) return 1;
          if (valB === null) return -1;
          if (valA !== valB) return (valA - valB) * dir;
          return (a.numericRank || 99999) - (b.numericRank || 99999);
        }
        if (col === 'cut') {
          const cutA = getWeeklyCutDetails(a).combinedCut;
          const cutB = getWeeklyCutDetails(b).combinedCut;
          if (cutA !== cutB) return (cutA - cutB) * dir;
          return (a.numericRank || 99999) - (b.numericRank || 99999);
        }
        return 0;
      });
    }

    // Update weekly sortable column header icons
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
      elements.weeklyTbody.innerHTML = `
        <tr>
          <td colspan="24" class="empty-state">No scorecards found for this week.</td>
        </tr>
      `;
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

      let holeCellsHtml = '';
      if (mode === 'gross') {
        if (r.grossScores && r.grossScores.length >= 18) {
          for (let h = 0; h < 18; h++) {
            const g = r.grossScores[h];
            const holePar = (state.course && state.course.holes && state.course.holes[h]) ? state.course.holes[h].par : 4;
            const tip = buildHoleTooltip(r, h);
            holeCellsHtml += `<td class="text-center hole-col" title="${escapeHtml(tip)}">${renderGrossScoreChip(g, holePar)}</td>`;
          }
        } else {
          for (let h = 0; h < 18; h++) {
            holeCellsHtml += `<td class="text-center hole-col" style="color: var(--text-light);">-</td>`;
          }
        }
      } else if (mode === 'nett') {
        if (r.grossScores && r.grossScores.length >= 18) {
          for (let h = 0; h < 18; h++) {
            const g = r.grossScores[h];
            const strokes = (r.holeStrokes && r.holeStrokes[h] !== undefined) ? r.holeStrokes[h] : 0;
            const holePar = (state.course && state.course.holes && state.course.holes[h]) ? state.course.holes[h].par : 4;
            const tip = buildHoleTooltip(r, h);
            if (g && g > 0) {
              const nett = g - strokes;
              holeCellsHtml += `<td class="text-center hole-col" title="${escapeHtml(tip)}">${renderGrossScoreChip(nett, holePar)}</td>`;
            } else {
              holeCellsHtml += `<td class="text-center hole-col" title="${escapeHtml(tip)}">${renderGrossScoreChip(0, holePar)}</td>`;
            }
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

      let totalCellDisplay = r.totalWithBonus !== undefined ? r.totalWithBonus : r.stablefordTotal;
      if (mode === 'gross') {
        const hasIncomplete = !r.grossScores || r.grossScores.length < 18 || r.grossScores.some(g => !g || g <= 0);
        totalCellDisplay = hasIncomplete ? 'NR' : r.grossTotal;
      } else if (mode === 'nett') {
        const hasIncomplete = !r.grossScores || r.grossScores.length < 18 || r.grossScores.some(g => !g || g <= 0);
        totalCellDisplay = hasIncomplete ? 'NR' : (r.grossTotal - (r.playingHcap || 0));
      } else if (mode === 'par3') {
        const par3Total = getPar3PointsTotal(r);
        totalCellDisplay = par3Total !== null ? par3Total : '-';
      }

      const ptsCellDisplay = mode === 'points'
        ? r.stablefordTotal
        : '<span style="color: var(--text-light);">-</span>';

      const bonusVal = r.bonusPoints || 0;
      const bonusCellDisplay = (mode === 'points' && bonusVal > 0)
        ? `<span class="bonus-pts-badge" title="${escapeHtml((r.bonusLabels || []).join(', ') || 'Bonus points')}">+${bonusVal}</span>`
        : '<span style="color: var(--text-light);">-</span>';

      const prizeBadgeHtml = (r.prizeMoney && r.prizeMoney > 0)
        ? ` <span class="sweep-prize-badge" title="Weekend Sweep Prize: £${r.prizeMoney.toFixed(2)}">💰 £${r.prizeMoney.toFixed(2)}</span>`
        : '';

      const { weeklyPerfCut, adHocCut, combinedCut } = getWeeklyCutDetails(r);

      const cutDisplay = combinedCut < 0
        ? `<span class="cut-val">${combinedCut.toFixed(1)}</span>`
        : '';

      const mobileCutDisplay = combinedCut < 0
        ? ` <span class="cut-val cut-val-mobile" title="Combined cut this week: ${combinedCut.toFixed(1)} (Cut: ${weeklyPerfCut.toFixed(1)}, Ad-hoc: ${adHocCut.toFixed(1)})">${combinedCut.toFixed(1)}</span>`
        : '';

      tr.innerHTML = `
        <td class="text-center"><span class="rank-badge ${rankClass}">${r.pos}</span></td>
        <td class="sticky-col-name player-name-cell">${escapeHtml(r.name)} <span class="player-hci">${formatPlayerHci(r.enteringHCI, r.playingHcap)}</span>${mobileCutDisplay}</td>
        ${holeCellsHtml}
        <td class="text-center pts-col">${ptsCellDisplay}</td>
        <td class="text-center bonus-col">${bonusCellDisplay}</td>
        <td class="text-center total-score-cell">${totalCellDisplay}</td>
        <td class="text-center cut-col">${cutDisplay}</td>
      `;

      tr.addEventListener('click', () => {
        toggleAccordion(tr, r);
      });

      elements.weeklyTbody.appendChild(tr);
    });
  }

  /**
   * Populate Eclectic Week Dropdown and sync Prev/Next buttons
   */
  function populateEclecticWeekSelector() {
    if (!elements.eclecticWeekSelect) return;
    elements.eclecticWeekSelect.innerHTML = '';
    if (state.weeksData.length === 0) {
      const opt = document.createElement('option');
      opt.value = 0;
      opt.textContent = 'No weeks recorded';
      elements.eclecticWeekSelect.appendChild(opt);
      return;
    }

    const currentWeek = state.eclecticWeek || state.latestWeek;
    state.weeksData.forEach(w => {
      const opt = document.createElement('option');
      opt.value = w.weekNum;
      opt.textContent = `Week ${w.weekNum}`;
      if (w.weekNum === currentWeek) {
        opt.selected = true;
      }
      elements.eclecticWeekSelect.appendChild(opt);
    });

    updateEclecticNavButtons();
  }

  function updateEclecticNavButtons() {
    const currentWeek = state.eclecticWeek || state.latestWeek;
    if (elements.btnEclecticPrev) {
      elements.btnEclecticPrev.disabled = currentWeek <= 1;
    }
    if (elements.btnEclecticNext) {
      elements.btnEclecticNext.disabled = currentWeek >= state.latestWeek;
    }
    if (elements.eclecticWeekSelect && elements.eclecticWeekSelect.value !== String(currentWeek)) {
      elements.eclecticWeekSelect.value = String(currentWeek);
    }
  }

  /**
   * Build Eclectic Table Headers with Hole info & Pars
   */
  function buildEclecticThead() {
    if (!elements.eclecticTheadTr) return;
    const holes = (state.course && Array.isArray(state.course.holes)) ? state.course.holes : [];

    let html = `
      <th class="text-center pos-col sortable-th" data-sort="pos" style="width: 4%;" title="Click to sort by Position (Low to High / High to Low)"><span class="th-full">Pos</span><span class="th-short">Pos</span><span class="sort-icon"></span></th>
      <th class="sticky-col-name player-name-col" style="width: 18%;"><span class="th-full">Player Name</span><span class="th-short">Player</span></th>
      <th class="text-center rounds-col sortable-th" data-sort="rounds" style="width: 5%;" title="Click to sort by Rounds Played (High to Low / Low to High)"><span class="th-full">PLD</span><span class="th-short">PLD</span><span class="sort-icon"></span></th>
      <th class="text-center total-score-col points-col sortable-th" data-sort="points" style="width: 5.5%;" title="Click to sort by Eclectic Total (High to Low / Low to High)"><span class="th-full">TOT</span><span class="th-short">TOT</span><span class="sort-icon"></span></th>
    `;

    // 18 Holes
    for (let h = 0; h < 18; h++) {
      const hole = holes[h];
      const par = hole ? hole.par : '-';
      const si = hole ? hole.si : '-';
      html += `<th class="text-center hole-col" title="Hole ${h + 1} (Par ${par}, SI ${si})">${h + 1}</th>`;
    }

    html += `
      <th class="text-center total-score-col nett-col sortable-th" data-sort="nett" style="width: 5.5%;" title="Click to sort by Nett Points (High to Low / Low to High)"><span class="th-full">Nett</span><span class="th-short">Nett</span><span class="sort-icon"></span></th>
    `;

    elements.eclecticTheadTr.innerHTML = html;
  }

  /**
   * Eclectic Competition Calculation Engine
   * 
   * How Eclectic Scoring Works:
   * 1. Purpose:
   *    - Compiles a "dream card" for each player by taking their personal highest
   *      Stableford score recorded on each of the 18 holes across all rounds played up to `asOfWeek`.
   * 2. Scoring Modes:
   *    - 'nett' (Default Mode):
   *      Ranked primarily by Nett Score = (Eclectic Total Points - Active Playing Handicap Strokes).
   *      If two players tie on Nett, the secondary tiebreaker is Eclectic Total Points (Gross).
   *    - 'total' (Gross Points Mode):
   *      Ranked primarily by Eclectic Total Points (Gross).
   *      If two players tie on Total, the secondary tiebreaker is Nett Score.
   * 3. Countback Cascade:
   *    - If players remain tied after primary and secondary checks, the countback cascade
   *      evaluates points on Back 9 (Holes 10-18), then Back 6 (Holes 13-18), then Back 3 (Holes 16-18),
   *      and finally Hole 18.
   * 4. Handicap Adjustment at Target Week:
   *    - Cumulative cuts received up to `targetWeek` are applied to the player's starting HCI.
   *    - Playing Handicap strokes are computed using the official WHS formula for Port Glasgow Golf Club.
   * 
   * @param {number|null} asOfWeek - Historical week number (defaults to active eclectic week)
   * @param {string} scoringMode - 'nett' or 'total'
   * @returns {Array<Object>} Sorted list of players with best 18-hole scores, totals, nett, and ranks
   */
  function getPreparedEclectic(asOfWeek, scoringMode) {
    const targetWeek = asOfWeek !== undefined && asOfWeek !== null
      ? parseInt(asOfWeek, 10)
      : (state.eclecticWeek || state.latestWeek);

    const mode = scoringMode || state.eclecticScoringMode || 'nett';
    const isNettMode = mode === 'nett';

    const list = [];

    // Step 1: Evaluate each player's played rounds
    state.processedMembers.forEach(player => {
      // Gather all valid 18-hole rounds played on or before targetWeek
      const eligibleRounds = [];
      if (player.weeklyRounds) {
        player.weeklyRounds.forEach((r, w) => {
          if (w <= targetWeek && r && Array.isArray(r.holePoints) && r.holePoints.length >= 18) {
            eligibleRounds.push(r);
          }
        });
      }

      const roundsCount = eligibleRounds.length;
      const bestHoles = Array(18).fill(null);
      const bestGrossHoles = Array(18).fill(null);
      let outTotal = 0;
      let inTotal = 0;
      let eclecticTotal = 0;
      let outGross = 0;
      let inGross = 0;
      let totGross = 0;

      // Extract the highest Stableford point value achieved on each hole
      // and best (lowest) gross score achieved on each hole
      if (roundsCount > 0) {
        for (let h = 0; h < 18; h++) {
          let maxVal = null;
          let minGross = null;
          for (let i = 0; i < eligibleRounds.length; i++) {
            const val = eligibleRounds[i].holePoints[h];
            if (val !== undefined && val !== null) {
              if (maxVal === null || val > maxVal) {
                maxVal = val;
              }
            }
            const g = eligibleRounds[i].grossScores ? eligibleRounds[i].grossScores[h] : null;
            if (g !== undefined && g !== null && g > 0) {
              if (minGross === null || g < minGross) {
                minGross = g;
              }
            }
          }
          bestHoles[h] = maxVal;
          bestGrossHoles[h] = minGross;
        }

        // Subtotals: Front 9 (Holes 1-9), Back 9 (Holes 10-18), and 18-Hole Total
        outTotal = bestHoles.slice(0, 9).reduce((sum, p) => sum + (p !== null ? p : 0), 0);
        inTotal = bestHoles.slice(9, 18).reduce((sum, p) => sum + (p !== null ? p : 0), 0);
        eclecticTotal = outTotal + inTotal;

        outGross = bestGrossHoles.slice(0, 9).reduce((sum, g) => sum + (g !== null ? g : 0), 0);
        inGross = bestGrossHoles.slice(9, 18).reduce((sum, g) => sum + (g !== null ? g : 0), 0);
        totGross = outGross + inGross;
      }

      // Countback metrics for tiebreaking
      const b9 = inTotal;
      const b6 = bestHoles.slice(12, 18).reduce((sum, p) => sum + (p !== null ? p : 0), 0);
      const b3 = bestHoles.slice(15, 18).reduce((sum, p) => sum + (p !== null ? p : 0), 0);
      const h18 = bestHoles[17] !== null ? bestHoles[17] : 0;

      // Compute player's active handicap and playing strokes as of targetWeek
      let cutsPriorToTarget = 0.0;
      if (player.weeklyCuts) {
        player.weeklyCuts.forEach((cutVal, w) => {
          if (w < targetWeek && cutVal !== null && cutVal !== undefined) {
            cutsPriorToTarget += cutVal;
          }
        });
      }
      const adHocPrior = getAdHocCutForPlayer(player.memberId, targetWeek);
      const enteringHciAtWeek = round1(player.origHCI + cutsPriorToTarget + adHocPrior);
      const roundAtWeek = player.weeklyRounds ? player.weeklyRounds.get(targetWeek) : null;
      const playingStrokesAtWeek = roundAtWeek
        ? roundAtWeek.playingHcap
        : calculatePlayingHandicap(enteringHciAtWeek, state.course);

      let cutsUpToTarget = cutsPriorToTarget;
      const thisCut = player.weeklyCuts ? player.weeklyCuts.get(targetWeek) : null;
      if (thisCut !== null && thisCut !== undefined) {
        cutsUpToTarget = round1(cutsUpToTarget + thisCut);
      }
      const adHocTarget = getAdHocCutForPlayer(player.memberId, targetWeek);
      const activeHciAtWeek = round1(player.origHCI + cutsUpToTarget + adHocTarget);
      const nettTotal = roundsCount > 0 ? (eclecticTotal - playingStrokesAtWeek) : null;

      list.push({
        memberId: player.memberId,
        name: player.name,
        inLeague: player.inLeague,
        currentHCI: activeHciAtWeek,
        playingStrokes: playingStrokesAtWeek,
        rounds: roundsCount,
        bestHoles: bestHoles,
        bestGrossHoles: bestGrossHoles,
        outTotal: outTotal,
        inTotal: inTotal,
        total: eclecticTotal,
        nett: nettTotal,
        outGross: outGross,
        inGross: inGross,
        totGross: totGross,
        b9: b9,
        b6: b6,
        b3: b3,
        h18: h18
      });
    });

    const activePlayers = list.filter(p => p.rounds > 0);
    const inactivePlayers = list.filter(p => p.rounds === 0);

    // Step 2: Sort active players based on active scoring mode and tiebreakers
    activePlayers.sort((a, b) => {
      if (isNettMode) {
        // 1. Primary: Nett DESC
        if (b.nett !== a.nett) return (b.nett ?? -999) - (a.nett ?? -999);
        // 2. Secondary tiebreak: Total DESC
        if (b.total !== a.total) return b.total - a.total;
      } else {
        // 1. Primary: Total DESC
        if (b.total !== a.total) return b.total - a.total;
        // 2. Secondary tiebreak: Nett DESC
        if (b.nett !== a.nett) return (b.nett ?? -999) - (a.nett ?? -999);
      }
      // Countback tiebreak: Back 9 > Back 6 > Back 3 > Hole 18
      if (b.b9 !== a.b9) return b.b9 - a.b9;
      if (b.b6 !== a.b6) return b.b6 - a.b6;
      if (b.b3 !== a.b3) return b.b3 - a.b3;
      if (b.h18 !== a.h18) return b.h18 - a.h18;
      return getSurname(a.name).localeCompare(getSurname(b.name)) || a.name.localeCompare(b.name);
    });

    inactivePlayers.sort((a, b) => getSurname(a.name).localeCompare(getSurname(b.name)) || a.name.localeCompare(b.name));

    // Assign rank badges with tied position support
    let i = 0;
    while (i < activePlayers.length) {
      let j = i + 1;
      while (
        j < activePlayers.length &&
        (isNettMode ? (activePlayers[j].nett === activePlayers[i].nett && activePlayers[j].total === activePlayers[i].total)
                    : (activePlayers[j].total === activePlayers[i].total && activePlayers[j].nett === activePlayers[i].nett)) &&
        activePlayers[j].b9 === activePlayers[i].b9 &&
        activePlayers[j].b6 === activePlayers[i].b6 &&
        activePlayers[j].b3 === activePlayers[i].b3 &&
        activePlayers[j].h18 === activePlayers[i].h18
      ) {
        j++;
      }

      const tiedGroupSize = j - i;
      const rankStr = tiedGroupSize > 1 ? `T${i + 1}` : `${i + 1}`;
      for (let k = i; k < j; k++) {
        activePlayers[k].pos = rankStr;
        activePlayers[k].numericRank = i + 1;
      }
      i = j;
    }

    inactivePlayers.forEach(p => {
      p.pos = '-';
      p.numericRank = 9999;
    });

    return [...activePlayers, ...inactivePlayers];
  }

  /**
   * View: Eclectic Competition Renderer
   */
  function renderEclecticView() {
    if (!elements.eclecticTbody) return;

    buildEclecticThead();

    const asOfWeek = state.eclecticWeek || state.latestWeek;
    const scoringMode = (elements.eclecticScoringMode ? elements.eclecticScoringMode.value : '') || state.eclecticScoringMode || 'nett';
    state.eclecticScoringMode = scoringMode;
    const isNettMode = scoringMode === 'nett';

    // Synchronize scoring mode dropdown if needed
    if (elements.eclecticScoringMode && elements.eclecticScoringMode.value !== scoringMode) {
      elements.eclecticScoringMode.value = scoringMode;
    }

    const list = getPreparedEclectic(asOfWeek, scoringMode);
    const query = (elements.eclecticSearch ? elements.eclecticSearch.value : '').trim().toLowerCase();

    // Subtitle indicator from tabs.json configuration
    if (elements.eclecticSubtitle) {
      const resolved = getResolvedTabInfoText('tab-eclectic', { weekNum: asOfWeek });
      elements.eclecticSubtitle.innerHTML = formatInfoTextHtml(resolved);
    }

    // Keep nav buttons & select synchronized
    updateEclecticNavButtons();

    // Apply Filter & Search (unplayed members hidden by default)
    const isMobile = window.innerWidth <= 1024;
    const hideNonLeague = isMobile ? false : (elements.eclecticHideNonLeague ? elements.eclecticHideNonLeague.checked : false);
    let filtered = list.filter(p => p.rounds > 0);

    if (hideNonLeague) {
      filtered = filtered.filter(p => p.inLeague);
    }

    if (query) {
      filtered = filtered.filter(p => p.name.toLowerCase().includes(query));
    }

    // Apply interactive column sort if user has clicked a sortable header
    if (state.eclecticSortCol) {
      const col = state.eclecticSortCol;
      const isDesc = state.eclecticSortDir === 'desc';

      filtered.sort((a, b) => {
        let diff = 0;
        if (col === 'pos') {
          // Lower rank = winner: 1st click sorts smallest to largest (asc)
          const aUnplayed = a.numericRank >= 9999;
          const bUnplayed = b.numericRank >= 9999;
          if (aUnplayed && !bUnplayed) return 1;
          if (!aUnplayed && bUnplayed) return -1;
          if (aUnplayed && bUnplayed) return 0;
          diff = isDesc ? (b.numericRank - a.numericRank) : (a.numericRank - b.numericRank);
        } else if (col === 'rounds') {
          diff = isDesc ? (b.rounds - a.rounds) : (a.rounds - b.rounds);
        } else if (col === 'points') {
          const aPts = a.rounds > 0 ? (a.total ?? 0) : -999999;
          const bPts = b.rounds > 0 ? (b.total ?? 0) : -999999;
          diff = isDesc ? (bPts - aPts) : (aPts - bPts);
        } else if (col === 'nett') {
          const aNett = (a.rounds > 0 && a.nett !== null) ? a.nett : -999999;
          const bNett = (b.rounds > 0 && b.nett !== null) ? b.nett : -999999;
          diff = isDesc ? (bNett - aNett) : (aNett - bNett);
        }

        // Secondary tiebreaker: standings rank
        if (diff !== 0) return diff;
        return a.numericRank - b.numericRank;
      });
    }

    // Synchronize sort indicators on eclectic table headers
    const sortThs = document.querySelectorAll('#eclectic-table th.sortable-th');
    sortThs.forEach(th => {
      const col = th.getAttribute('data-sort');
      const icon = th.querySelector('.sort-icon');
      if (state.eclecticSortCol === col) {
        th.classList.add('sort-active');
        if (icon) {
          icon.textContent = state.eclecticSortDir === 'desc' ? ' ▼' : ' ▲';
        }
      } else {
        th.classList.remove('sort-active');
        if (icon) {
          icon.textContent = '';
        }
      }
    });

    // Previous week rank lookup for movement indicator
    let prevRankMap = null;
    if (asOfWeek > 1) {
      const prevList = getPreparedEclectic(asOfWeek - 1, scoringMode);
      prevRankMap = new Map(prevList.map(p => [p.memberId, p.numericRank]));
    }

    // Render Table Rows
    elements.eclecticTbody.innerHTML = '';
    if (filtered.length === 0) {
      elements.eclecticTbody.innerHTML = `
        <tr>
          <td colspan="23" class="empty-state">No matching members found for current filter.</td>
        </tr>
      `;
      return;
    }

    filtered.forEach(p => {
      const tr = document.createElement('tr');

      let rankClass = '';
      if (p.numericRank === 1) rankClass = 'rank-top-1';
      else if (p.numericRank === 2) rankClass = 'rank-top-2';
      else if (p.numericRank === 3) rankClass = 'rank-top-3';

      let rankTitle = `Position: ${p.pos}`;
      if (prevRankMap && p.numericRank < 9999) {
        const prevRank = prevRankMap.get(p.memberId);
        if (prevRank !== undefined && prevRank < 9999) {
          const diff = prevRank - p.numericRank;
          if (diff > 0) {
            rankTitle += ` (▲ Up ${diff} place${diff > 1 ? 's' : ''} from Week ${asOfWeek - 1})`;
          } else if (diff < 0) {
            rankTitle += ` (▼ Down ${Math.abs(diff)} place${Math.abs(diff) > 1 ? 's' : ''} from Week ${asOfWeek - 1})`;
          } else {
            rankTitle += ` (Unchanged from Week ${asOfWeek - 1})`;
          }
        } else {
          rankTitle += ` (New entrant in Week ${asOfWeek})`;
        }
      }

      // Holes 1 to 18
      let holesHtml = '';
      for (let h = 0; h < 18; h++) {
        const pt = p.bestHoles[h];
        holesHtml += `<td class="text-center hole-col">${renderPointChip(pt)}</td>`;
      }

      const totalHtml = p.rounds > 0
        ? `<strong style="color: var(--text-dark); font-size: 0.98rem; font-variant-numeric: tabular-nums;" title="Eclectic Total Stableford points">${p.total}</strong>`
        : `<span style="color: var(--text-light);">-</span>`;

      const nettHtml = (p.rounds > 0 && p.nett !== null)
        ? `<strong style="color: var(--text-dark); font-size: 0.98rem; font-variant-numeric: tabular-nums;" title="Nett Score: ${p.total} points - ${p.playingStrokes} strokes = ${p.nett}">${p.nett}</strong>`
        : `<span style="color: var(--text-light);">-</span>`;

      tr.className = 'clickable-row';
      tr.title = `${rankTitle} • Click to view eclectic scorecard breakdown`;
      tr.innerHTML = `
        <td class="text-center"><span class="rank-badge ${rankClass}" title="${escapeHtml(rankTitle)}">${p.pos}</span></td>
        <td class="sticky-col-name player-name-cell">${escapeHtml(p.name)} <span class="player-hci">${formatPlayerHci(p.currentHCI, p.playingStrokes)}</span></td>
        <td class="text-center rounds-col font-bold">${p.rounds}</td>
        <td class="text-center total-score-cell points-cell">${totalHtml}</td>
        ${holesHtml}
        <td class="text-center total-score-cell nett-cell">${nettHtml}</td>
      `;

      tr.addEventListener('click', () => {
        toggleEclecticAccordion(tr, p);
      });

      elements.eclecticTbody.appendChild(tr);
    });
  }

  /**
   * Populate Magic 2's Week Dropdown and sync Prev/Next buttons
   */
  function populateMagic2sWeekSelector() {
    if (!elements.magic2sWeekSelect) return;
    elements.magic2sWeekSelect.innerHTML = '';
    if (state.weeksData.length === 0) {
      const opt = document.createElement('option');
      opt.value = 0;
      opt.textContent = 'No weeks recorded';
      elements.magic2sWeekSelect.appendChild(opt);
      return;
    }

    const currentWeek = state.magic2sWeek || state.latestWeek;
    state.weeksData.forEach(w => {
      const opt = document.createElement('option');
      opt.value = w.weekNum;
      opt.textContent = `Week ${w.weekNum}`;
      if (w.weekNum === currentWeek) {
        opt.selected = true;
      }
      elements.magic2sWeekSelect.appendChild(opt);
    });

    updateMagic2sNavButtons();
  }

  function updateMagic2sNavButtons() {
    const currentWeek = state.magic2sWeek || state.latestWeek;
    if (elements.btnMagic2sPrev) {
      elements.btnMagic2sPrev.disabled = currentWeek <= 1;
    }
    if (elements.btnMagic2sNext) {
      elements.btnMagic2sNext.disabled = currentWeek >= state.latestWeek;
    }
    if (elements.magic2sWeekSelect && elements.magic2sWeekSelect.value !== String(currentWeek)) {
      elements.magic2sWeekSelect.value = String(currentWeek);
    }
  }

  /**
   * Magic 2's Competition Engine & Prize Pot Processor
   * 
   * How Magic 2's Works:
   * 1. Entry Fee & Prize Fund Mechanics:
   *    - Driven by config/prizes.json (default £1.00 per entrant).
   *    - Total Magic 2's Fund = (Total Entrants [Open + League]) x £1.00.
   *    - Weekly League Prize Pot = (League Entrants) x £1.00.
   *    - End of Season Fund = Total Magic 2's Fund - Weekly League Prize Pot (accumulates weekly).
   * 2. Eligibility to Win:
   *    - ONLY registered Winter League members (inLeague === true) can win shares of the prize pot.
   * 3. Qualifying Holes for Magic 2's:
   *    - 3 Par 3 holes are drawn for each week from config/magic2s.json. A gross score of 2 on
   *      any of these 3 drawn holes qualifies.
   *    - Bonus Twos: Any gross score of 2 on Par 4 or Par 5 holes also qualifies as a bonus.
   * 4. Multi-Share & Equal Distribution:
   *    - Every qualifying 2 earns 1 equal share of that week's total available pot.
   *    - If a player cards two 2s on eligible holes, they receive 2 shares.
   * 5. Rollover Engine:
   *    - If no eligible 2s are scored by league members in a week, the ENTIRE pot (weekly pot + any
   *      accumulated rollover) rolls forward to the next round.
   * 
   * @returns {void} Populates state.magic2sWeeklyPots map for all weeks 1 to latestWeek
   */
  function calculateMagic2sPots() {
    state.magic2sWeeklyPots.clear();
    const cfg = state.magic2sConfig || DEFAULT_MAGIC2S_CONFIG;
    const prizesCfg = state.prizesConfig || DEFAULT_PRIZES_CONFIG;
    const magic2sFee = (prizesCfg.magic2s && typeof prizesCfg.magic2s.entryFee === 'number')
      ? prizesCfg.magic2s.entryFee
      : 1.00;
    const allowPar4and5 = (cfg && cfg.allowPar4And5Twos !== undefined) ? cfg.allowPar4And5Twos : true;
    const courseHoles = (state.course && Array.isArray(state.course.holes)) ? state.course.holes : [];

    let rollover = 0.0;
    let cumulativeEndOfSeason = 0.0;

    // Process every completed week chronologically so rollovers carry forward accurately
    for (let w = 1; w <= state.latestWeek; w++) {
      const results = state.weeklyResults.get(w) || [];
      const drawnHoles = (cfg && cfg.weeks && cfg.weeks[String(w)]) ? cfg.weeks[String(w)] : [];

      const totalEntrants = results.length;
      const leagueEntrants = results.filter(r => r.inLeague).length;
      const nonLeagueEntrants = totalEntrants - leagueEntrants;

      // 1. Magic 2's Fund: All entrants in the field contribute £1
      const magic2sFund = totalEntrants * magic2sFee;

      // 2. Weekly League Prize Pot: League members' portion
      const weeklyPrizePot = leagueEntrants * magic2sFee;

      // 3. End of Season Fund: Non-league contributions accumulate for season-end prizes
      const endOfSeasonWeekly = magic2sFund - weeklyPrizePot;
      cumulativeEndOfSeason += endOfSeasonWeekly;

      // 4. Available Weekly Prize Pot: current weekly pot + rollover from previous unwon rounds
      const rolloverIn = rollover;
      const totalAvailablePot = weeklyPrizePot + rolloverIn;

      const winners = [];
      let totalTwosInWeek = 0;

      // Evaluate each scorecard for qualifying gross 2s
      results.forEach(r => {
        // Only Winter League members are eligible to win
        if (!r || !r.inLeague || !r.grossScores) return;

        const qualifyingHoles = [];
        r.grossScores.forEach((g, idx) => {
          if (g === 2) {
            const holeNum = idx + 1;
            const holeMeta = courseHoles[idx] || { hole: holeNum, par: 4, si: 18 };
            const isPar3 = holeMeta.par === 3;
            const isDrawn = drawnHoles.includes(holeNum);
            const isBonus = allowPar4and5 && holeMeta.par >= 4;

            // Hole qualifies if it's a drawn Par 3 OR a bonus Par 4/5
            if ((isPar3 && isDrawn) || isBonus) {
              qualifyingHoles.push({
                hole: holeNum,
                par: holeMeta.par,
                si: holeMeta.si,
                isBonus: isBonus,
                strokes: (r.holeStrokes && r.holeStrokes[idx] !== undefined) ? r.holeStrokes[idx] : 0,
                points: (r.holePoints && r.holePoints[idx] !== undefined) ? r.holePoints[idx] : 0
              });
            }
          }
        });

        if (qualifyingHoles.length > 0) {
          totalTwosInWeek += qualifyingHoles.length;
          winners.push({
            weekNum: w,
            memberId: r.memberId,
            name: r.name,
            inLeague: true,
            enteringHCI: r.enteringHCI,
            playingHandicap: r.playingHandicap,
            stablefordTotal: r.stablefordTotal,
            b9: r.b9,
            b6: r.b6,
            b3: r.b3,
            h18: r.h18,
            magic2Count: qualifyingHoles.length,
            qualifyingHoles: qualifyingHoles,
            roundResult: r,
            prizeMoney: 0
          });
        }
      });

      let sharePerTwo = 0.0;
      let rolloverOut = 0.0;

      if (totalTwosInWeek > 0) {
        sharePerTwo = totalAvailablePot / totalTwosInWeek;
        winners.forEach(winner => {
          winner.prizeMoney = Math.round(winner.magic2Count * sharePerTwo * 100) / 100;
          if (winner.roundResult) {
            winner.roundResult.magic2sPrize = winner.prizeMoney;
          }
        });
        rolloverOut = 0.0;
      } else {
        // Unwon prize pot rolls over to following round
        rolloverOut = totalAvailablePot;
      }

      // Sort winners: most Magic 2s DESC, stablefordTotal DESC, countback DESC, surname ASC
      winners.sort((a, b) => {
        if (b.magic2Count !== a.magic2Count) return b.magic2Count - a.magic2Count;
        if (b.stablefordTotal !== a.stablefordTotal) return b.stablefordTotal - a.stablefordTotal;
        if (b.b9 !== a.b9) return b.b9 - a.b9;
        return getSurname(a.name).localeCompare(getSurname(b.name)) || a.name.localeCompare(b.name);
      });

      winners.forEach((wObj, idx) => {
        wObj.pos = idx + 1;
      });

      // Also collect all league members who scored ANY gross 2 this week
      const allTwosEntries = [];
      results.forEach(r => {
        if (!r || !r.inLeague || !r.grossScores) return;

        let hasAnyTwo = false;
        r.grossScores.forEach(g => {
          if (g === 2) hasAnyTwo = true;
        });

        if (hasAnyTwo) {
          const winner = winners.find(win => win.memberId === r.memberId);
          allTwosEntries.push({
            weekNum: w,
            memberId: r.memberId,
            name: r.name,
            inLeague: true,
            enteringHCI: r.enteringHCI,
            playingHandicap: r.playingHandicap,
            stablefordTotal: r.stablefordTotal,
            b9: r.b9,
            b6: r.b6,
            b3: r.b3,
            h18: r.h18,
            magic2Count: winner ? winner.magic2Count : 0,
            qualifyingHoles: winner ? winner.qualifyingHoles : [],
            roundResult: r,
            prizeMoney: winner ? winner.prizeMoney : 0
          });
        }
      });

      // Sort allTwosEntries: Magic 2 winners first (by magic2Count DESC, prizeMoney DESC, stablefordTotal DESC), then regular 2s (stablefordTotal DESC, surname ASC)
      allTwosEntries.sort((a, b) => {
        if (b.magic2Count !== a.magic2Count) return b.magic2Count - a.magic2Count;
        if (b.prizeMoney !== a.prizeMoney) return b.prizeMoney - a.prizeMoney;
        if (b.stablefordTotal !== a.stablefordTotal) return b.stablefordTotal - a.stablefordTotal;
        if (b.b9 !== a.b9) return b.b9 - a.b9;
        return getSurname(a.name).localeCompare(getSurname(b.name)) || a.name.localeCompare(b.name);
      });

      state.magic2sWeeklyPots.set(w, {
        weekNum: w,
        drawnHoles: drawnHoles,
        entryFee: magic2sFee,
        totalEntrants: totalEntrants,
        leagueEntrants: leagueEntrants,
        nonLeagueEntrants: nonLeagueEntrants,
        magic2sFund: magic2sFund,
        weeklyPrizePot: weeklyPrizePot,
        rolloverIn: rolloverIn,
        totalAvailablePot: totalAvailablePot,
        endOfSeasonWeekly: endOfSeasonWeekly,
        endOfSeasonCumulative: cumulativeEndOfSeason,
        totalTwos: totalTwosInWeek,
        sharePerTwo: sharePerTwo,
        rolloverOut: rolloverOut,
        winners: winners,
        allTwosEntries: allTwosEntries
      });

      rollover = rolloverOut;
    }
  }

  /**
   * Helper: Retrieve Magic 2's data for a specific week
   */
  function getMagic2sForWeek(weekNum) {
    if (!state.magic2sWeeklyPots.has(weekNum)) {
      calculateMagic2sPots();
    }
    return state.magic2sWeeklyPots.get(weekNum) || {
      weekNum,
      drawnHoles: [],
      entryFee: 1.0,
      totalEntrants: 0,
      leagueEntrants: 0,
      nonLeagueEntrants: 0,
      magic2sFund: 0,
      weeklyPrizePot: 0,
      rolloverIn: 0,
      totalAvailablePot: 0,
      endOfSeasonWeekly: 0,
      endOfSeasonCumulative: 0,
      totalTwos: 0,
      sharePerTwo: 0,
      rolloverOut: 0,
      winners: [],
      allTwosEntries: []
    };
  }

  /**
   * View: Magic 2's Competition Renderer (Round view)
   */
  function renderMagic2sView() {
    if (!elements.magic2sWeeklyTbody) return;

    populateMagic2sWeekSelector();

    const asOfWeek = state.magic2sWeek || state.latestWeek;
    const query = (elements.magic2sSearch ? elements.magic2sSearch.value : '').trim().toLowerCase();

    const potData = getMagic2sForWeek(asOfWeek);
    const drawnHoles = potData.drawnHoles;

    if (elements.magic2sSubtitle) {
      elements.magic2sSubtitle.innerHTML = formatInfoTextHtml(getResolvedTabInfoText('tab-magic2s', { weekNum: asOfWeek }));
    }

    // Par 3 holes list: prefer active course par-3s (1, 9, 12, 13, 17, 18), fallback to config / default
    const coursePar3s = (state.course && Array.isArray(state.course.holes))
      ? state.course.holes.filter(h => h.par === 3).map(h => h.hole)
      : null;
    const cfg = state.magic2sConfig || DEFAULT_MAGIC2S_CONFIG;
    const par3Holes = (coursePar3s && coursePar3s.length === 6)
      ? coursePar3s
      : ((cfg && Array.isArray(cfg.par3Holes)) ? cfg.par3Holes : [1, 9, 12, 13, 17, 18]);

    // Helper: Build the 6 Par 3 chips (or full-width Bonus Par 4/5 banner) for an entry
    function buildPar3ChipsHtml(entry, drawnList) {
      if (!entry.isRollover && Array.isArray(entry.qualifyingHoles)) {
        const bonusHoles = entry.qualifyingHoles.filter(q => q.isBonus);
        if (bonusHoles.length > 0) {
          const banners = bonusHoles.map(q =>
            `<span class="par3-bonus-banner" title="Hole ${q.hole} (Par ${q.par}): Gross 2 on Par ${q.par} (Bonus Magic 2!)">🔥${q.hole} (Par ${q.par})</span>`
          );
          return `<div class="par3-chips-wrapper">${banners.join('')}</div>`;
        }
      }

      const chips = [];
      const grossScores = (entry.roundResult && entry.roundResult.grossScores) ? entry.roundResult.grossScores : null;

      par3Holes.forEach(h => {
        const isDrawn = drawnList.includes(h);

        if (entry.isRollover) {
          if (isDrawn) {
            chips.push(`<span class="par3-chip qualifier" title="Hole ${h} (Par 3): Qualifier for Week ${entry.weekNum}">${h}</span>`);
          } else {
            chips.push(`<span class="par3-chip non-qualifier" title="Hole ${h} (Par 3): Non-qualifier for Week ${entry.weekNum}">${h}</span>`);
          }
          return;
        }

        const g = grossScores ? grossScores[h - 1] : null;
        const scoredTwo = (g === 2);
        const isMagic = isDrawn && scoredTwo;

        if (isMagic) {
          chips.push(`<span class="par3-chip magic2" title="Hole ${h} (Par 3): MAGIC 2! Gross score: 2">${h}</span>`);
        } else if (isDrawn) {
          chips.push(`<span class="par3-chip qualifier" title="Hole ${h} (Par 3): Qualifier (Drawn) • Score: ${g !== null ? g : '-'}">${h}</span>`);
        } else {
          // Non-qualifier
          if (scoredTwo) {
            chips.push(`<span class="par3-chip non-qualifier scored-two" title="Hole ${h} (Par 3): Non-qualifier (Not drawn) • Scored 2">${h}</span>`);
          } else {
            chips.push(`<span class="par3-chip non-qualifier" title="Hole ${h} (Par 3): Non-qualifier (Not drawn) • Score: ${g !== null ? g : '-'}">${h}</span>`);
          }
        }
      });

      return `<div class="par3-chips-wrapper">${chips.join('')}</div>`;
    }

    // Render Drawn Holes & Prize Fund Banner
    if (elements.magic2sDrawCard) {
      const chipsHtml = drawnHoles.map(h => `<span class="magic2s-draw-chip">🎯 Hole ${h} (Par 3)</span>`).join('');
      const bonusHtml = `<span class="magic2s-bonus-chip" title="Any gross 2 scored on a Par 4 or Par 5 is also eligible!">⭐ Any Par 4 / Par 5 Gross 2</span>`;

      let prizeStatusHtml = '';
      if (potData.totalTwos > 0) {
        prizeStatusHtml = `
          <span class="magic2s-pot-pill">
            League Payout: <strong>£${potData.sharePerTwo.toFixed(2)}</strong> / 2
          </span>
          <span style="color: #166534; font-weight: 700; font-size: 0.825rem;">
            ${potData.totalTwos} Magic 2${potData.totalTwos > 1 ? 's' : ''} (${potData.winners.length} winner${potData.winners.length > 1 ? 's' : ''})
          </span>
        `;
      } else {
        prizeStatusHtml = `
          <span class="magic2s-rollover-badge" title="No Magic 2s scored by league members this round. The Prize Pot rolls over to next week!">
            🚨 Pot Rolls Over to Round ${asOfWeek + 1}: £${potData.rolloverOut.toFixed(2)}
          </span>
        `;
      }

      let rolloverInBadge = '';
      if (potData.rolloverIn > 0) {
        rolloverInBadge = `<span class="magic2s-rollover-in" title="Includes £${potData.rolloverIn.toFixed(2)} rolled over from previous round">Rollover in: +£${potData.rolloverIn.toFixed(2)}</span>`;
      }

      elements.magic2sDrawCard.innerHTML = `
        <div>
          <div style="font-size: 0.78rem; font-weight: 700; color: #166534; text-transform: uppercase; letter-spacing: 0.04em; margin-bottom: 0.25rem;">
            Week ${asOfWeek} Eligible Holes (Drawn Par 3s)
          </div>
          <div class="magic2s-draw-holes">
            ${chipsHtml}
            ${bonusHtml}
          </div>
        </div>
        <div style="display: flex; align-items: center; gap: 0.5rem; flex-wrap: wrap;">
          ${rolloverInBadge}
          ${prizeStatusHtml}
        </div>
      `;
    }

    // Render Financial & Entrant Breakdown Metric Cards
    if (elements.magic2sMetricsCard) {
      elements.magic2sMetricsCard.innerHTML = `
        <div class="magic2s-stat-card">
          <span class="stat-label">Total Entrants</span>
          <span class="stat-val">${potData.totalEntrants}</span>
          <span class="stat-sub">Field size (Open + League)</span>
        </div>
        <div class="magic2s-stat-card">
          <span class="stat-label">League Entrants</span>
          <span class="stat-val val-blue">${potData.leagueEntrants}</span>
          <span class="stat-sub">Eligible for Magic 2's pot</span>
        </div>
        <div class="magic2s-stat-card">
          <span class="stat-label">Magic 2's Fund</span>
          <span class="stat-val">£${potData.magic2sFund.toFixed(2)}</span>
          <span class="stat-sub">${potData.totalEntrants} entrants × £${potData.entryFee.toFixed(2)}</span>
        </div>
        <div class="magic2s-stat-card highlight-pot">
          <span class="stat-label">Magic 2's Prize Pot</span>
          <span class="stat-val val-green">£${potData.totalAvailablePot.toFixed(2)}</span>
          <span class="stat-sub">${potData.leagueEntrants} league × £${potData.entryFee.toFixed(2)}${potData.rolloverIn > 0 ? ` (+£${potData.rolloverIn.toFixed(2)} roll)` : ''}</span>
        </div>
        <div class="magic2s-stat-card highlight-eos">
          <span class="stat-label">End of Season Fund</span>
          <span class="stat-val">£${potData.endOfSeasonWeekly.toFixed(2)}</span>
          <span class="stat-sub">Fund - Prize Pot (Season: £${potData.endOfSeasonCumulative.toFixed(2)})</span>
        </div>
      `;
    }

    // Collect entries (players who scored 2s, plus rollover if applicable) for active week asOfWeek only
    const allEntries = [];
    const w = asOfWeek;
    const wPotData = getMagic2sForWeek(w);
    const drawnHolesList = wPotData.drawnHoles || [];
    const twosList = (wPotData && Array.isArray(wPotData.allTwosEntries)) ? wPotData.allTwosEntries : [];

    // 1. If no league member scored a Magic 2 this week, include the rollover entry FIRST as the topmost entry for this week
    const hasMagicWinners = wPotData && Array.isArray(wPotData.winners) && wPotData.winners.length > 0;
    if (!hasMagicWinners && wPotData) {
      const rollAmt = (typeof wPotData.rolloverOut === 'number' && wPotData.rolloverOut > 0)
        ? wPotData.rolloverOut
        : (wPotData.totalAvailablePot || 0);
      allEntries.push({
        isRollover: true,
        weekNum: w,
        name: 'No Winner',
        rolloverAmount: rollAmt,
        nextWeek: w + 1,
        drawnHoles: drawnHolesList
      });
    }

    // 2. Add all players who scored 2s in active week w
    twosList.forEach(entry => {
      allEntries.push({
        ...entry,
        drawnHoles: drawnHolesList
      });
    });

    // Filter Entries (filtered by search query)
    let filtered = allEntries;
    if (query) {
      filtered = filtered.filter(entry => {
        if (entry.isRollover) {
          return 'no winner rolled over rollover'.includes(query);
        }
        return entry.name.toLowerCase().includes(query);
      });
    }

    elements.magic2sWeeklyTbody.innerHTML = '';
    if (filtered.length === 0) {
      let emptyMsg = '';
      if (allEntries.length === 0) {
        emptyMsg = `No 2's or Magic 2's recorded in Week ${asOfWeek}.`;
      } else {
        emptyMsg = `No matching 2's records found for "${escapeHtml(query)}" in Week ${asOfWeek}.`;
      }

      elements.magic2sWeeklyTbody.innerHTML = `
        <tr>
          <td colspan="5" class="empty-state">${emptyMsg}</td>
        </tr>
      `;
      return;
    }

    filtered.forEach((entry) => {
      const tr = document.createElement('tr');

      if (entry.isRollover) {
        tr.className = 'magic2s-row-rollover';
        tr.title = `Week ${entry.weekNum}: No Magic 2s scored. £${entry.rolloverAmount.toFixed(2)} rolled over to Week ${entry.nextWeek}.`;

        tr.innerHTML = `
          <td class="text-center font-bold week-cell"><span class="badge-week" title="Week ${entry.weekNum}">${entry.weekNum}</span></td>
          <td class="sticky-col-name player-name-cell"><span class="magic2s-no-winner-badge">No Winner</span></td>
          <td class="text-center magic2s-count-cell"><span class="badge-twos-zero">0</span></td>
          <td class="text-center magic2s-details-col"><span class="magic2s-rollover-details">£${entry.rolloverAmount.toFixed(2)} Rolled Over</span></td>
          <td class="text-center font-bold magic2s-prize-cell"><span class="magic2s-rollover-amt" title="£${entry.rolloverAmount.toFixed(2)} rolled over to Week ${entry.nextWeek}">£${entry.rolloverAmount.toFixed(2)} <span class="rollover-tag">roll</span></span></td>
        `;
      } else {
        tr.className = 'clickable-row';
        tr.title = 'Click to view hole-by-hole scorecard';

        const sharesLabel = entry.magic2Count > 1 ? ` <span style="font-size: 0.72rem; color: var(--text-muted); font-weight: normal;">(${entry.magic2Count} shares)</span>` : '';
        const magicBadge = entry.magic2Count > 0
          ? `<span class="badge-twos-count">${entry.magic2Count}</span>`
          : `<span class="badge-twos-zero" title="Scored 2, but on non-qualifier">0</span>`;
        const prizeCellContent = entry.prizeMoney > 0
          ? `<span style="color: #166534; font-size: 0.88rem;">£${entry.prizeMoney.toFixed(2)}${sharesLabel}</span>`
          : `<span style="color: var(--text-light);">-</span>`;

        const isNonMagicTwo = !entry.magic2Count || entry.magic2Count === 0;
        if (isNonMagicTwo) {
          tr.classList.add('row-non-magic-two');
        }

        const displayName = isNonMagicTwo
          ? `<span class="player-name-strike" title="Scored 2 on non-qualifying hole (Not a Magic 2)">${escapeHtml(entry.name)}</span>`
          : `<span class="player-name-magic">${escapeHtml(entry.name)}</span>`;

        tr.innerHTML = `
          <td class="text-center font-bold week-cell"><span class="badge-week" title="Week ${entry.weekNum}">${entry.weekNum}</span></td>
          <td class="sticky-col-name player-name-cell">${displayName} <span class="player-hci">${formatPlayerHci(entry.enteringHCI, entry.playingHandicap)}</span></td>
          <td class="text-center magic2s-count-cell">${magicBadge}</td>
          <td class="text-center magic2s-details-col">${buildPar3ChipsHtml(entry, entry.drawnHoles)}</td>
          <td class="text-center font-bold magic2s-prize-cell">${prizeCellContent}</td>
        `;

        tr.addEventListener('click', () => {
          toggleAccordion(tr, entry.roundResult, entry);
        });
      }

      elements.magic2sWeeklyTbody.appendChild(tr);
    });
  }

  /**
   * Generates the complete HTML for the Player Rounds Table (The Full Record)
   * Rendered inside the Winter League accordion for any member.
   * 
   * @param {Object} player - Processed member object (from state.processedMembers)
   * @param {string} [tableId] - Optional DOM ID for the table
   * @param {number|null} [maxWeek] - Optional week ceiling
   * @returns {string} Complete HTML string for the table-card component
   */
  function buildPlayerRoundsTableCardHtml(player, tableId = '', maxWeek = null) {
    if (!player) return '';

    // Determine counting weeks for Best 10 highlight (filtered up to maxWeek if specified)
    const countingWeeks = new Set();
    if (player.inLeague && player.leagueScores && player.leagueScores.length > 0) {
      const eligible = (typeof maxWeek === 'number' && maxWeek > 0)
        ? player.leagueScores.filter(s => s.weekNum <= maxWeek)
        : player.leagueScores;
      const sorted = [...eligible].sort((a, b) => b.points - a.points || a.weekNum - b.weekNum);
      const top10 = sorted.slice(0, 10);
      top10.forEach(s => countingWeeks.add(s.weekNum));
    }

    const weeksToRender = (typeof maxWeek === 'number' && maxWeek > 0)
      ? (state.weeksData || []).filter(w => w.weekNum <= maxWeek)
      : (state.weeksData || []);

    let rowsHtml = '';
    if (weeksToRender.length === 0) {
      rowsHtml = `
        <tr>
          <td colspan="24" class="empty-state">No competition rounds recorded yet to this point.</td>
        </tr>
      `;
    } else {
      weeksToRender.forEach(w => {
        const r = player.weeklyRounds ? player.weeklyRounds.get(w.weekNum) : null;
        if (r) {
          let holeCellsHtml = '';
          if (r.holePoints && r.holePoints.length >= 18) {
            for (let h = 0; h < 18; h++) {
              const pt = r.holePoints[h] !== undefined ? r.holePoints[h] : '-';
              const tip = buildHoleTooltip(r, h);
              holeCellsHtml += `<td class="text-center hole-col" title="${escapeHtml(tip)}">${renderPointChip(pt)}</td>`;
            }
          } else {
            for (let h = 0; h < 18; h++) {
              holeCellsHtml += `<td class="text-center hole-col" style="color: var(--text-light);">-</td>`;
            }
          }

          const isCounting = countingWeeks.has(r.weekNum);
          const hasBonus = (r.bonusPoints || 0) > 0;
          const displayPts = hasBonus ? (r.totalWithBonus !== undefined ? r.totalWithBonus : (r.stablefordTotal + r.bonusPoints)) : r.stablefordTotal;
          const bonusSuffix = hasBonus
            ? ` <span class="bonus-inline-tag" title="${r.stablefordTotal} base pts + ${r.bonusPoints} bonus">(+${r.bonusPoints})</span>`
            : '';
          const totalCellContent = isCounting
            ? `<span class="badge-counting-total" title="Counts toward season Best 10">${displayPts}</span>${bonusSuffix}`
            : (player.inLeague && countingWeeks.size > 0
                ? `<span class="non-counting-total" title="Non-counting round">${displayPts}</span>${bonusSuffix}`
                : `<span class="total-score-val">${displayPts}</span>${bonusSuffix}`);

          const cutDisplay = r.cut < 0
            ? `<span class="cut-val">${r.cut.toFixed(1)}</span>`
            : (r.cut > 0
                ? `<span class="increase-val">+${r.cut.toFixed(1)}</span>`
                : '');

          const sweepWinnings = typeof r.prizeMoney === 'number' ? r.prizeMoney : 0;
          const magic2sWinnings = typeof r.magic2sPrize === 'number' ? r.magic2sPrize : 0;
          const weekMoney = Math.round((sweepWinnings + magic2sWinnings) * 100) / 100;

          let moneyDisplay = '<span style="color: var(--text-light);">-</span>';
          if (weekMoney > 0) {
            const parts = [];
            if (sweepWinnings > 0) parts.push(`Sweep: £${sweepWinnings.toFixed(2)}`);
            if (magic2sWinnings > 0) parts.push(`2's: £${magic2sWinnings.toFixed(2)}`);
            const titleStr = parts.join(' • ');
            moneyDisplay = `<span class="sweep-prize-badge font-bold" title="${escapeHtml(titleStr)}">💰 £${weekMoney.toFixed(2)}</span>`;
          }

          rowsHtml += `
            <tr class="clickable-row player-round-row" data-week="${r.weekNum}" title="Click to view hole-by-hole scorecard">
              <td class="text-center font-bold week-col">${r.weekNum}</td>
              <td class="text-center hci-col">${r.enteringHCI !== undefined ? r.enteringHCI.toFixed(1) : '-'}</td>
              <td class="text-center cut-col">${cutDisplay}</td>
              <td class="text-center strokes-col font-bold">${r.playingHcap}</td>
              ${holeCellsHtml}
              <td class="text-center total-score-cell">${totalCellContent}</td>
              <td class="text-center round-money-col">${moneyDisplay}</td>
            </tr>
          `;
        } else {
          // Did not play this week -> show week row with blank cells
          let blankHoles = '';
          for (let h = 0; h < 18; h++) {
            blankHoles += `<td class="text-center hole-col" style="color: var(--text-light);">-</td>`;
          }

          rowsHtml += `
            <tr class="unplayed-week-row">
              <td class="text-center font-bold week-col" style="color: var(--text-muted);">${w.weekNum}</td>
              <td class="text-center hci-col" style="color: var(--text-light);">-</td>
              <td class="text-center cut-col"></td>
              <td class="text-center strokes-col" style="color: var(--text-light);">-</td>
              ${blankHoles}
              <td class="text-center total-score-cell" style="color: var(--text-light);">-</td>
              <td class="text-center round-money-col" style="color: var(--text-light);">-</td>
            </tr>
          `;
        }
      });
    }

    const idAttr = tableId ? ` id="${tableId}"` : '';

    return `
      <div class="table-card player-record-table-card">
        <div class="table-responsive">
          <table class="data-table player-rounds-table"${idAttr}>
            <thead>
              <tr>
                <th class="text-center week-col" style="width: 48px;">Week</th>
                <th class="text-center hci-col" style="width: 48px;" title="Entering Handicap Index">HCI</th>
                <th class="text-center cut-col" style="width: 48px;" title="Handicap adjustment earned this week">CUT</th>
                <th class="text-center strokes-col" style="width: 52px;" title="Playing handicap strokes"><span class="th-full">Strokes</span><span class="th-short">Hcap</span></th>
                <th class="text-center hole-col" title="Hole 1 points">1</th>
                <th class="text-center hole-col" title="Hole 2 points">2</th>
                <th class="text-center hole-col" title="Hole 3 points">3</th>
                <th class="text-center hole-col" title="Hole 4 points">4</th>
                <th class="text-center hole-col" title="Hole 5 points">5</th>
                <th class="text-center hole-col" title="Hole 6 points">6</th>
                <th class="text-center hole-col" title="Hole 7 points">7</th>
                <th class="text-center hole-col" title="Hole 8 points">8</th>
                <th class="text-center hole-col" title="Hole 9 points">9</th>
                <th class="text-center hole-col" title="Hole 10 points">10</th>
                <th class="text-center hole-col" title="Hole 11 points">11</th>
                <th class="text-center hole-col" title="Hole 12 points">12</th>
                <th class="text-center hole-col" title="Hole 13 points">13</th>
                <th class="text-center hole-col" title="Hole 14 points">14</th>
                <th class="text-center hole-col" title="Hole 15 points">15</th>
                <th class="text-center hole-col" title="Hole 16 points">16</th>
                <th class="text-center hole-col" title="Hole 17 points">17</th>
                <th class="text-center hole-col" title="Hole 18 points">18</th>
                <th class="text-center total-score-col" style="width: 52px;" title="Total Stableford points">TOT</th>
                <th class="text-center round-money-col" style="width: 65px;" title="Combined Weekly Sweep & Magic 2's Prize Money">MONEY</th>
              </tr>
            </thead>
            <tbody class="player-rounds-tbody">
              ${rowsHtml}
            </tbody>
          </table>
        </div>
      </div>
    `;
  }

  /**
   * Attaches interactive scorecard toggle handlers to each played round row
   * in any rendered player rounds table container.
   */
  function attachPlayerRoundsHandlers(container, player) {
    if (!container || !player) return;
    const rows = container.querySelectorAll('.player-round-row');
    rows.forEach(tr => {
      const weekNum = parseInt(tr.getAttribute('data-week'), 10);
      const r = player.weeklyRounds ? player.weeklyRounds.get(weekNum) : null;
      if (r) {
        tr.addEventListener('click', (e) => {
          e.stopPropagation();
          togglePlayerAccordion(tr, r);
        });
      }
    });
  }

  /**
   * Delegates player rounds table accordion toggle to the unified scorecard accordion system.
   */
  function togglePlayerAccordion(tr, round) {
    toggleAccordion(tr, round);
  }

  /**
   * Scorecard Accordion Display (Inline below player row)
   */
  function toggleAccordion(tr, round, extra = null) {
    const tbody = tr.parentElement;
    const isOpen = tr.classList.contains('accordion-open');

    // Remove any currently open accordion row in this table's tbody
    if (tbody) {
      const existingOpenRows = tbody.querySelectorAll('.clickable-row.accordion-open');
      existingOpenRows.forEach(row => row.classList.remove('accordion-open'));
      const existingDetails = tbody.querySelectorAll('.accordion-detail-row');
      existingDetails.forEach(detail => detail.remove());
    }

    // If the clicked row was already open, closing is complete
    if (isOpen) {
      return;
    }

    // Open this row
    tr.classList.add('accordion-open');
    const detailTr = document.createElement('tr');
    detailTr.className = 'accordion-detail-row';
    const detailTd = document.createElement('td');
    detailTd.colSpan = tr.cells.length || 23;
    detailTd.innerHTML = buildScorecardTableHtml(round, extra);
    detailTr.appendChild(detailTd);
    tr.after(detailTr);
  }

  /**
   * Scorecard HTML Builder Engine
   * 
   * How Scorecards Work:
   * 1. Responsive Architecture:
   *    - Desktop (> 1024px): Renders a traditional horizontal scorecard showing Holes 1-9 (OUT),
   *      Holes 10-18 (IN), and Total columns for Par, Stroke Index, Handicap Strokes, Gross,
   *      Nett, and Stableford Points.
   *    - Mobile (<= 1024px, optimized for 360x760): Renders an upright vertical table with 7 equal-width
   *      columns (14.28% each): Hole, Par, SI, Gross, Strokes, Nett, Points. Fits 100% on screen
   *      with zero horizontal scrolling.
   * 2. No Return (NR) Official Golf Rules:
   *    - A gross or nett total can only be posted if every single hole in that nine was completed.
   *    - If a player records a 0 / pickup on any hole 1-9: OUT gross & nett totals display 'NR'.
   *    - If a player records a 0 / pickup on any hole 10-18: IN gross & nett totals display 'NR'.
   *    - If either nine contains an incomplete hole: TOTAL displays 'NR'.
   *    - Stableford points continue to be earned hole-by-hole regardless of pickups.
   * 3. Gross 2 Visual Highlight:
   *    - Any hole where gross score === 2 receives a distinctive emerald badge.
   * 
   * @param {Object} round - Processed round object containing grossScores, holeStrokes, holePoints
   * @returns {string} Rendered scorecard HTML string
   */
  function buildScorecardTableHtml(round, extra = null) {
    if (!state.course) return '';

    const holes = state.course.holes;
    const gross = round.grossScores || [];
    const strokes = round.holeStrokes || [];
    const points = round.holePoints || [];

    // Calculate Nett score per hole
    const nett = [];
    for (let h = 0; h < 18; h++) {
      const g = gross[h];
      const s = strokes[h] !== undefined ? strokes[h] : 0;
      if (g !== undefined && g !== null && g > 0) {
        nett.push(g - s);
      } else {
        nett.push(0);
      }
    }

    const parsOut = holes.slice(0, 9).map(h => h.par);
    const parsIn = holes.slice(9, 18).map(h => h.par);
    const outPars = parsOut.reduce((a, h) => a + h, 0);
    const inPars = parsIn.reduce((a, h) => a + h, 0);
    const totPars = outPars + inPars;

    const sisOut = holes.slice(0, 9).map(h => h.si);
    const sisIn = holes.slice(9, 18).map(h => h.si);

    const strokesOut = strokes.slice(0, 9);
    const strokesIn = strokes.slice(9, 18);
    const outStrokes = strokesOut.reduce((a, s) => a + s, 0);
    const inStrokes = strokesIn.reduce((a, s) => a + s, 0);
    const totStrokes = outStrokes + inStrokes;

    const grossOut = gross.slice(0, 9);
    const grossIn = gross.slice(9, 18);

    // Front 9 / Back 9 / Overall zero score checks
    const hasZeroGrossFront9 = grossOut.some(g => !g || g <= 0);
    const hasZeroGrossBack9 = grossIn.some(g => !g || g <= 0);
    const hasZeroGrossOverall = hasZeroGrossFront9 || hasZeroGrossBack9;

    const nrBadge = '<span style="color: #b91c1c; font-weight: 800;">NR</span>';
    const outGross = hasZeroGrossFront9 ? nrBadge : grossOut.reduce((a, g) => a + g, 0);
    const inGross = hasZeroGrossBack9 ? nrBadge : grossIn.reduce((a, g) => a + g, 0);
    const totGross = hasZeroGrossOverall ? nrBadge : (grossOut.reduce((a, g) => a + g, 0) + grossIn.reduce((a, g) => a + g, 0));

    const nettOut = nett.slice(0, 9);
    const nettIn = nett.slice(9, 18);
    const outNett = hasZeroGrossFront9 ? nrBadge : nettOut.reduce((a, n) => a + n, 0);
    const inNett = hasZeroGrossBack9 ? nrBadge : nettIn.reduce((a, n) => a + n, 0);
    const totNett = hasZeroGrossOverall ? nrBadge : (nettOut.reduce((a, n) => a + n, 0) + nettIn.reduce((a, n) => a + n, 0));

    const ptsOut = points.slice(0, 9);
    const ptsIn = points.slice(9, 18);
    const outPts = ptsOut.reduce((a, p) => a + p, 0);
    const inPts = ptsIn.reduce((a, p) => a + p, 0);
    const totPts = outPts + inPts;

    // Helper row builder for Desktop Horizontal Table
    const buildRow = (label, outArr, outTot, inArr, inTot, grandTot, isBold = false, isPoints = false, isStrokeRow = false, isGrossRow = false) => {
      let html = `<td class="sc-label-col">${label}</td>`;
      outArr.forEach(v => {
        let content;
        let cellClass = 'sc-hole-col';
        if (isPoints) {
          content = renderPointChip(v);
        } else if (v === 0 && !isStrokeRow) {
          content = `<span style="color: var(--text-light);">-</span>`;
        } else {
          if (isGrossRow && v === 2) {
            content = `<span class="score-gross-2">2</span>`;
            cellClass += ' cell-gross-2';
          } else {
            content = (v !== undefined && v !== null) ? v : '-';
          }
        }
        html += `<td class="${cellClass}">${content}</td>`;
      });
      html += `<td class="sc-subtot-col">${outTot}</td>`;
      inArr.forEach(v => {
        let content;
        let cellClass = 'sc-hole-col';
        if (isPoints) {
          content = renderPointChip(v);
        } else if (v === 0 && !isStrokeRow) {
          content = `<span style="color: var(--text-light);">-</span>`;
        } else {
          if (isGrossRow && v === 2) {
            content = `<span class="score-gross-2">2</span>`;
            cellClass += ' cell-gross-2';
          } else {
            content = (v !== undefined && v !== null) ? v : '-';
          }
        }
        html += `<td class="${cellClass}">${content}</td>`;
      });
      html += `<td class="sc-subtot-col">${inTot}</td>`;
      html += `<td class="sc-tot-col">${grandTot}</td>`;
      return `<tr ${isBold ? 'style="font-weight: 600;"' : ''}>${html}</tr>`;
    };

    // Build Vertical Mobile Scorecard Table Rows
    let vRowsHtml = '';
    for (let h = 0; h < 18; h++) {
      const holeNum = h + 1;
      const isOut = holeNum <= 9;
      const nineClass = isOut ? 'sc-nine-out' : 'sc-nine-in';
      const parVal = holes[h].par;
      const siVal = holes[h].si;
      const rcvdVal = strokes[h] !== undefined ? strokes[h] : 0;
      const gVal = gross[h];
      const nVal = nett[h];
      const pVal = points[h] !== undefined ? points[h] : 0;

      let grossDisplay;
      let grossCellClass = '';
      if (gVal === 2) {
        grossDisplay = '<span class="score-gross-2">2</span>';
        grossCellClass = ' cell-gross-2';
      } else if (gVal !== undefined && gVal !== null && gVal > 0) {
        grossDisplay = gVal;
      } else {
        grossDisplay = nrBadge;
      }

      const nettDisplay = (gVal !== undefined && gVal !== null && gVal > 0) ? nVal : nrBadge;
      const pointsDisplay = renderPointChip(pVal);

      vRowsHtml += `
        <tr class="${nineClass}">
          <td class="sc-v-hole" style="width: 14.2857% !important; text-align: center !important; box-sizing: border-box !important;">${holeNum}</td>
          <td style="width: 14.2857% !important; text-align: center !important; box-sizing: border-box !important;">${parVal}</td>
          <td style="width: 14.2857% !important; text-align: center !important; box-sizing: border-box !important; color: var(--text-muted);">${siVal}</td>
          <td class="${grossCellClass}" style="width: 14.2857% !important; text-align: center !important; box-sizing: border-box !important;">${grossDisplay}</td>
          <td style="width: 14.2857% !important; text-align: center !important; box-sizing: border-box !important;">${rcvdVal}</td>
          <td class="font-bold" style="width: 14.2857% !important; text-align: center !important; box-sizing: border-box !important;">${nettDisplay}</td>
          <td style="width: 14.2857% !important; text-align: center !important; box-sizing: border-box !important;">${pointsDisplay}</td>
        </tr>
      `;

      if (holeNum === 9) {
        vRowsHtml += `
          <tr class="sc-subtot-row sc-nine-out">
            <td class="sc-v-hole" style="width: 14.2857% !important; text-align: center !important; box-sizing: border-box !important;">OUT</td>
            <td style="width: 14.2857% !important; text-align: center !important; box-sizing: border-box !important;">${outPars}</td>
            <td style="width: 14.2857% !important; text-align: center !important; box-sizing: border-box !important;">-</td>
            <td style="width: 14.2857% !important; text-align: center !important; box-sizing: border-box !important;">${outGross}</td>
            <td style="width: 14.2857% !important; text-align: center !important; box-sizing: border-box !important;">${outStrokes}</td>
            <td class="font-bold" style="width: 14.2857% !important; text-align: center !important; box-sizing: border-box !important;">${outNett}</td>
            <td style="width: 14.2857% !important; text-align: center !important; box-sizing: border-box !important;"><span class="score-chip score-good" style="min-width:0; width:26px; height:20px; font-size:0.72rem; padding:0; margin:0 auto; display:inline-flex;">${outPts}</span></td>
          </tr>
        `;
      }

      if (holeNum === 18) {
        vRowsHtml += `
          <tr class="sc-subtot-row sc-nine-in">
            <td class="sc-v-hole" style="width: 14.2857% !important; text-align: center !important; box-sizing: border-box !important;">IN</td>
            <td style="width: 14.2857% !important; text-align: center !important; box-sizing: border-box !important;">${inPars}</td>
            <td style="width: 14.2857% !important; text-align: center !important; box-sizing: border-box !important;">-</td>
            <td style="width: 14.2857% !important; text-align: center !important; box-sizing: border-box !important;">${inGross}</td>
            <td style="width: 14.2857% !important; text-align: center !important; box-sizing: border-box !important;">${inStrokes}</td>
            <td class="font-bold" style="width: 14.2857% !important; text-align: center !important; box-sizing: border-box !important;">${inNett}</td>
            <td style="width: 14.2857% !important; text-align: center !important; box-sizing: border-box !important;"><span class="score-chip score-good" style="min-width:0; width:26px; height:20px; font-size:0.72rem; padding:0; margin:0 auto; display:inline-flex;">${inPts}</span></td>
          </tr>
        `;
      }
    }

    vRowsHtml += `
      <tr class="sc-grandtot-row">
        <td class="sc-v-hole" style="width: 14.2857% !important; text-align: center !important; box-sizing: border-box !important;">TOTAL</td>
        <td style="width: 14.2857% !important; text-align: center !important; box-sizing: border-box !important;">${totPars}</td>
        <td style="width: 14.2857% !important; text-align: center !important; box-sizing: border-box !important;">-</td>
        <td style="width: 14.2857% !important; text-align: center !important; box-sizing: border-box !important;">${totGross}</td>
        <td style="width: 14.2857% !important; text-align: center !important; box-sizing: border-box !important;">${totStrokes}</td>
        <td class="font-bold" style="width: 14.2857% !important; text-align: center !important; box-sizing: border-box !important;">${totNett}</td>
        <td style="width: 14.2857% !important; text-align: center !important; box-sizing: border-box !important;"><span class="score-chip score-high" style="min-width:0; width:26px; height:20px; font-size:0.72rem; padding:0; margin:0 auto; display:inline-flex;">${totPts}</span></td>
      </tr>
    `;

    let magic2sPrizeBanner = '';
    if (extra && typeof extra.prizeMoney === 'number') {
      if (extra.prizeMoney > 0) {
        const sharesText = (extra.magic2Count > 1) ? ` <span class="shares-tag">(${extra.magic2Count} shares)</span>` : '';
        magic2sPrizeBanner = `
          <div class="accordion-magic2s-prize-banner">
            <div class="m2s-prize-left">
              <span class="m2s-prize-icon">🪄</span>
              <span class="m2s-prize-label">Magic 2's Prize Won:</span>
            </div>
            <div class="m2s-prize-right">
              <span class="m2s-prize-value">£${extra.prizeMoney.toFixed(2)}</span>${sharesText}
            </div>
          </div>
        `;
      } else {
        magic2sPrizeBanner = `
          <div class="accordion-magic2s-prize-banner no-prize">
            <div class="m2s-prize-left">
              <span class="m2s-prize-icon">ℹ️</span>
              <span class="m2s-prize-label">Magic 2's Prize:</span>
            </div>
            <div class="m2s-prize-right">
              <span class="m2s-prize-value">£0.00</span>
              <span class="m2s-prize-note">(Non-qualifying 2)</span>
            </div>
          </div>
        `;
      }
    }

    let handicapBadgesHtml = '';
    if (round && (round.enteringHCI !== undefined || round.currentHCI !== undefined)) {
      const currentHciVal = round.enteringHCI !== undefined ? round.enteringHCI : round.currentHCI;
      const currentHciDisplay = (typeof currentHciVal === 'number' && !isNaN(currentHciVal))
        ? (typeof formatPlayerHci === 'function' ? formatPlayerHci(currentHciVal, round.playingHcap) : currentHciVal.toFixed(1))
        : '-';

      const cutVal = (round.cut !== undefined && round.cut !== null) ? round.cut : 0;
      let cutDisplay = '0.0';
      let cutPillClass = '';
      if (cutVal < 0) {
        cutDisplay = cutVal.toFixed(1);
        cutPillClass = 'sc-pill-danger';
      } else if (cutVal > 0) {
        cutDisplay = `+${cutVal.toFixed(1)}`;
        cutPillClass = 'sc-pill-increase';
      } else {
        cutDisplay = '0.0';
      }

      const roundWk = (round && typeof round.weekNum === 'number')
        ? round.weekNum
        : (state.selectedWeek || state.latestWeek || 1);
      const mId = round ? round.memberId : null;
      const nextWk = roundWk + 1;

      const adHocVal = (mId && typeof getAdHocCutForPlayer === 'function')
        ? getAdHocCutForPlayer(mId, roundWk)
        : ((round && round.adHocCut !== undefined && round.adHocCut !== null) ? round.adHocCut : 0);

      const adHocNextDiff = (mId && typeof getAdHocCutForPlayer === 'function')
        ? round1(getAdHocCutForPlayer(mId, nextWk) - adHocVal)
        : 0;

      const newHciVal = (typeof currentHciVal === 'number' && !isNaN(currentHciVal))
        ? round1(currentHciVal + cutVal + adHocNextDiff)
        : null;
      let newHciDisplay = '-';
      if (newHciVal !== null) {
        const activeCourse = (typeof getCourseSetupForDate === 'function' && (round.date || round.playedDate))
          ? getCourseSetupForDate(round.date || round.playedDate || '')
          : (state.courseSetup || state.course || null);
        const newPlayingStrokes = (activeCourse && typeof calculatePlayingHandicap === 'function')
          ? calculatePlayingHandicap(newHciVal, activeCourse)
          : null;
        newHciDisplay = typeof formatPlayerHci === 'function'
          ? formatPlayerHci(newHciVal, newPlayingStrokes)
          : newHciVal.toFixed(1);
      }

      const playedDay = (round && (round.day || round.playedDay)) ? String(round.day || round.playedDay).trim() : '';
      let dayPillHtml = '';
      if (playedDay) {
        const isSat = playedDay.toLowerCase().startsWith('sat');
        const isSun = playedDay.toLowerCase().startsWith('sun');
        const isMon = playedDay.toLowerCase().startsWith('mon');
        const dayClass = isSat ? 'day-sat' : (isSun ? 'day-sun' : (isMon ? 'day-mon' : ''));
        dayPillHtml = `<span class="sc-pill sc-pill-day ${dayClass}" style="white-space: nowrap;" title="Round played on ${escapeHtml(playedDay)}">Day: <strong>${escapeHtml(playedDay)}</strong></span>`;
      }

      let adHocPillHtml = '';
      if (adHocVal !== 0) {
        const adHocDisplay = adHocVal < 0 ? adHocVal.toFixed(1) : `+${adHocVal.toFixed(1)}`;
        adHocPillHtml += `<span class="sc-pill sc-pill-danger" style="white-space: nowrap;" title="Active ad-hoc handicap cut: ${adHocDisplay} stroke(s)">Ad-hoc Cut: <strong>${adHocDisplay}</strong></span>`;
      }

      const upcomingCuts = (mId && typeof getAdHocCutsListForPlayer === 'function')
        ? getAdHocCutsListForPlayer(mId).filter(e => Number(e.startWeek) === nextWk)
        : [];

      if (upcomingCuts.length > 0) {
        upcomingCuts.forEach(uc => {
          const uVal = typeof uc.cut === 'number' ? uc.cut : (parseFloat(uc.cut) || 0);
          const uDisplay = uVal < 0 ? uVal.toFixed(1) : `+${uVal.toFixed(1)}`;
          adHocPillHtml += `<span class="sc-pill sc-pill-danger" style="white-space: nowrap;" title="Upcoming ad-hoc handicap cut: ${uDisplay} stroke(s) starting in Week ${nextWk}">Ad-hoc Cut: <strong>${uDisplay}</strong> <span style="font-size: 0.72rem; font-weight: 600; opacity: 0.9;">(Wk ${nextWk})</span></span>`;
        });
      } else if (mId && typeof getAdHocCutForPlayer === 'function') {
        if (adHocNextDiff !== 0 && adHocVal === 0) {
          const uDisplay = adHocNextDiff < 0 ? adHocNextDiff.toFixed(1) : `+${adHocNextDiff.toFixed(1)}`;
          adHocPillHtml += `<span class="sc-pill sc-pill-danger" style="white-space: nowrap;" title="Upcoming ad-hoc handicap cut: ${uDisplay} stroke(s) starting in Week ${nextWk}">Ad-hoc Cut: <strong>${uDisplay}</strong> <span style="font-size: 0.72rem; font-weight: 600; opacity: 0.9;">(Wk ${nextWk})</span></span>`;
        }
      }

      let countbackPillHtml = '';
      if (round && round.b9 !== undefined && round.b6 !== undefined && round.b3 !== undefined) {
        const cb9 = round.b9WithBonus !== undefined ? round.b9WithBonus : round.b9;
        const cb6 = round.b6WithBonus !== undefined ? round.b6WithBonus : round.b6;
        const cb3 = round.b3WithBonus !== undefined ? round.b3WithBonus : round.b3;
        countbackPillHtml = `<span class="sc-pill" style="white-space: nowrap;" title="Countback: Back 9 / Back 6 / Back 3">Countback: <strong>${cb9}/${cb6}/${cb3}</strong></span>`;
      }

      let bonusPillHtml = '';
      if (round && (round.bonusPoints || 0) > 0) {
        const bLabels = (round.bonusLabels || []).join(', ');
        bonusPillHtml = `<span class="sc-pill sc-pill-bonus" style="white-space: nowrap;" title="${escapeHtml(bLabels || 'Bonus points')} (applied to Stableford, Winter League &amp; Cup; not used for handicapping)">Bonus: <strong>+${round.bonusPoints}</strong></span>`;
      }

      handicapBadgesHtml = `
        <div class="scorecard-accordion-header" style="margin-bottom: 0.65rem;">
          <div class="sc-header-pills">
            <span class="sc-pill" style="white-space: nowrap;" title="Playing handicap index entering this round">Current HCI: <strong>${currentHciDisplay}</strong></span>
            ${adHocPillHtml}
            <span class="sc-pill ${cutPillClass}" style="white-space: nowrap;" title="Handicap adjustment / cut earned from this round">Cut: <strong>${cutDisplay}</strong></span>
            <span class="sc-pill sc-pill-highlight" style="white-space: nowrap;" title="Updated handicap index for next week">New HCI: <strong>${newHciDisplay}</strong></span>
            ${bonusPillHtml}
            ${countbackPillHtml}
            ${dayPillHtml}
          </div>
        </div>
      `;
    }

    return `
      <div class="scorecard-accordion-box">
        ${magic2sPrizeBanner}
        ${handicapBadgesHtml}
        <!-- Desktop Horizontal Scorecard View (> 1024px) -->
        <div class="table-responsive scorecard-horizontal-view">
          <table class="scorecard-detail-table">
            <thead>
              <tr>
                <th class="sc-label-col">Hole</th>
                <th class="sc-hole-col">1</th>
                <th class="sc-hole-col">2</th>
                <th class="sc-hole-col">3</th>
                <th class="sc-hole-col">4</th>
                <th class="sc-hole-col">5</th>
                <th class="sc-hole-col">6</th>
                <th class="sc-hole-col">7</th>
                <th class="sc-hole-col">8</th>
                <th class="sc-hole-col">9</th>
                <th class="sc-subtot-col">OUT</th>
                <th class="sc-hole-col">10</th>
                <th class="sc-hole-col">11</th>
                <th class="sc-hole-col">12</th>
                <th class="sc-hole-col">13</th>
                <th class="sc-hole-col">14</th>
                <th class="sc-hole-col">15</th>
                <th class="sc-hole-col">16</th>
                <th class="sc-hole-col">17</th>
                <th class="sc-hole-col">18</th>
                <th class="sc-subtot-col">IN</th>
                <th class="sc-tot-col">TOT</th>
              </tr>
            </thead>
            <tbody>
              ${buildRow('Par', parsOut, outPars, parsIn, inPars, totPars, false, false, true)}
              ${buildRow('SI', sisOut, '-', sisIn, '-', '-', false, false, true)}
              ${buildRow('Gross', grossOut, outGross, grossIn, inGross, totGross, true, false, false, true)}
              ${buildRow('Strokes', strokesOut, outStrokes, strokesIn, inStrokes, totStrokes, false, false, true)}
              ${buildRow('Nett', nettOut, outNett, nettIn, inNett, totNett, true, false, false)}
              ${buildRow('Points', ptsOut, outPts, ptsIn, inPts, totPts, true, true, false)}
            </tbody>
          </table>
        </div>

        <!-- Mobile Vertical Scorecard View (<= 1024px) -->
        <div class="scorecard-vertical-view">
          <table class="scorecard-vertical-table" style="table-layout: fixed !important; width: 100% !important; border-collapse: collapse !important;">
            <colgroup>
              <col style="width: 14.2857% !important;">
              <col style="width: 14.2857% !important;">
              <col style="width: 14.2857% !important;">
              <col style="width: 14.2857% !important;">
              <col style="width: 14.2857% !important;">
              <col style="width: 14.2857% !important;">
              <col style="width: 14.2857% !important;">
            </colgroup>
            <thead>
              <tr>
                <th style="width: 14.2857% !important; padding: 0.4rem 1px !important; box-sizing: border-box !important;">Hole</th>
                <th style="width: 14.2857% !important; padding: 0.4rem 1px !important; box-sizing: border-box !important;">Par</th>
                <th style="width: 14.2857% !important; padding: 0.4rem 1px !important; box-sizing: border-box !important;">SI</th>
                <th style="width: 14.2857% !important; padding: 0.4rem 1px !important; box-sizing: border-box !important;">Gross</th>
                <th style="width: 14.2857% !important; padding: 0.4rem 1px !important; box-sizing: border-box !important;">Strokes</th>
                <th style="width: 14.2857% !important; padding: 0.4rem 1px !important; box-sizing: border-box !important;">Nett</th>
                <th style="width: 14.2857% !important; padding: 0.4rem 1px !important; box-sizing: border-box !important;">Points</th>
              </tr>
            </thead>
            <tbody>
              ${vRowsHtml}
            </tbody>
          </table>
        </div>

        <div class="accordion-stats-bar" style="margin-top: 0.65rem;">
        </div>
      </div>
    `;
  }

  /**
   * Leaderboard Accordion: Best 10 Counting Scores & Summary Breakdown
   */
  function toggleLeaderboardAccordion(tr, player) {
    const tbody = tr.parentElement;
    const isOpen = tr.classList.contains('accordion-open');

    if (tbody) {
      tbody.querySelectorAll('.clickable-row.accordion-open').forEach(r => r.classList.remove('accordion-open'));
      tbody.querySelectorAll('.accordion-detail-row').forEach(d => d.remove());
    }

    if (isOpen) return;

    const currentWeek = state.leaderboardWeek || state.latestWeek;

    tr.classList.add('accordion-open');
    const detailTr = document.createElement('tr');
    detailTr.className = 'accordion-detail-row';
    const detailTd = document.createElement('td');
    detailTd.colSpan = tr.cells.length || 15;
    detailTd.innerHTML = buildLeaderboardAccordionHtml(player, currentWeek);
    detailTr.appendChild(detailTd);
    tr.after(detailTr);

    const fullPlayer = state.processedMembers.get(player.memberId);
    if (fullPlayer) {
      attachPlayerRoundsHandlers(detailTd, fullPlayer);
    }
  }

  /**
   * Builds the Best 10 Counting Scores accordion card for Winter League
   * 
   * Features:
   * - Counting grid with 10 slots showing points, week number, and color chip tier.
   * - Counting scoring average and single best round highlight.
   * - Full player season record table matching Player Tracker view.
   * - Quick-navigation button to the player's full profile.
   * 
   * @param {Object} p - Prepared leaderboard player object
   * @param {number|null} [asOfWeek] - Optional active week filter (defaults to state.leaderboardWeek)
   * @returns {string} HTML string
   */
  function buildLeaderboardAccordionHtml(p, asOfWeek = null) {
    const targetWeek = (typeof asOfWeek === 'number' && asOfWeek > 0)
      ? asOfWeek
      : (state.leaderboardWeek || state.latestWeek);
    const fullPlayer = state.processedMembers.get(p.memberId);
    const fullRecordHtml = fullPlayer ? buildPlayerRoundsTableCardHtml(fullPlayer, '', targetWeek) : '';
    const allPlayedScores = p.allScores || p.best10 || [];
    let scoresChipsHtml = '';

    if (allPlayedScores.length === 0) {
      for (let k = 0; k < 10; k++) {
        scoresChipsHtml += `
          <div class="lb-counting-card lb-counting-empty" title="Open counting slot #${k + 1}">
            <span class="lb-counting-rank">#${k + 1}</span>
            <span class="score-chip score-empty">-</span>
            <span class="lb-counting-week">Open</span>
          </div>
        `;
      }
    } else {
      // 1. Counting Scores (#1 to #10)
      for (let k = 0; k < 10; k++) {
        const s = allPlayedScores[k];
        if (s !== undefined) {
          const hmClass = getScoreHeatmapClass(s.points);
          scoresChipsHtml += `
            <div class="lb-counting-card" title="Week ${s.weekNum}: ${s.points} pts (Counting Score #${k + 1})">
              <span class="lb-counting-rank">#${k + 1}</span>
              <span class="score-chip ${hmClass}">${s.points}</span>
              <span class="lb-counting-week">Wk ${s.weekNum}</span>
            </div>
          `;
        } else {
          scoresChipsHtml += `
            <div class="lb-counting-card lb-counting-empty" title="Open counting slot #${k + 1}">
              <span class="lb-counting-rank">#${k + 1}</span>
              <span class="score-chip score-empty">-</span>
              <span class="lb-counting-week">Open</span>
            </div>
          `;
        }
      }

      // 2. If player has more than 10 scores, display vertical Cut Line separator and non-counting scores (#11+) on the same line
      if (allPlayedScores.length > 10) {
        scoresChipsHtml += `
          <div class="lb-scores-v-divider" title="Cut Line: Scores #1–#10 count toward season total; scores #11+ do not count">
            <div class="lb-v-line"></div>
            <div class="lb-v-badge">CUT</div>
            <div class="lb-v-line"></div>
          </div>
        `;

        for (let k = 10; k < allPlayedScores.length; k++) {
          const s = allPlayedScores[k];
          const hmClass = getScoreHeatmapClass(s.points);
          scoresChipsHtml += `
            <div class="lb-counting-card lb-card-dropped" title="Week ${s.weekNum}: ${s.points} pts (Non-counting drop score #${k + 1})">
              <span class="lb-counting-rank">#${k + 1}</span>
              <span class="score-chip ${hmClass}">${s.points}</span>
              <span class="lb-counting-week">Wk ${s.weekNum}</span>
            </div>
          `;
        }
      }
    }

    const mId = p ? p.memberId : null;
    const currentAdHoc = (mId && typeof getAdHocCutForPlayer === 'function')
      ? getAdHocCutForPlayer(mId, targetWeek)
      : ((p && p.adHocCut !== undefined && p.adHocCut !== null) ? p.adHocCut : 0);

    const nextWk = targetWeek + 1;
    let adHocPillHtml = '';

    if (currentAdHoc !== 0) {
      const adHocDisplay = currentAdHoc < 0 ? currentAdHoc.toFixed(1) : `+${currentAdHoc.toFixed(1)}`;
      adHocPillHtml += `<span class="sc-pill sc-pill-danger" style="white-space: nowrap;" title="Active ad-hoc handicap cut: ${adHocDisplay} stroke(s)">Ad-hoc Cut: <strong>${adHocDisplay}</strong></span>`;
    }

    const upcomingCuts = (mId && typeof getAdHocCutsListForPlayer === 'function')
      ? getAdHocCutsListForPlayer(mId).filter(e => Number(e.startWeek) === nextWk)
      : [];

    if (upcomingCuts.length > 0) {
      upcomingCuts.forEach(uc => {
        const uVal = typeof uc.cut === 'number' ? uc.cut : (parseFloat(uc.cut) || 0);
        const uDisplay = uVal < 0 ? uVal.toFixed(1) : `+${uVal.toFixed(1)}`;
        adHocPillHtml += `<span class="sc-pill sc-pill-danger" style="white-space: nowrap;" title="Upcoming ad-hoc handicap cut: ${uDisplay} stroke(s) starting in Week ${nextWk}">Ad-hoc Cut: <strong>${uDisplay}</strong> <span style="font-size: 0.72rem; font-weight: 600; opacity: 0.9;">(Wk ${nextWk})</span></span>`;
      });
    } else if (mId && typeof getAdHocCutForPlayer === 'function') {
      const nextCut = getAdHocCutForPlayer(mId, nextWk);
      const diff = round1(nextCut - currentAdHoc);
      if (diff !== 0 && currentAdHoc === 0) {
        const uDisplay = diff < 0 ? diff.toFixed(1) : `+${diff.toFixed(1)}`;
        adHocPillHtml += `<span class="sc-pill sc-pill-danger" style="white-space: nowrap;" title="Upcoming ad-hoc handicap cut: ${uDisplay} stroke(s) starting in Week ${nextWk}">Ad-hoc Cut: <strong>${uDisplay}</strong> <span style="font-size: 0.72rem; font-weight: 600; opacity: 0.9;">(Wk ${nextWk})</span></span>`;
      }
    }

    const newHciVal = p.newHCI !== undefined ? p.newHCI : p.currentHCI;
    const newPlayingStrokes = p.playingStrokes !== undefined
      ? p.playingStrokes
      : (typeof calculatePlayingHandicap === 'function' ? calculatePlayingHandicap(newHciVal, state.course) : null);
    const newHciDisplay = (typeof formatPlayerHci === 'function')
      ? formatPlayerHci(newHciVal, newPlayingStrokes)
      : newHciVal.toFixed(1);

    const totalCutsDisplay = p.totalCuts < 0
      ? p.totalCuts.toFixed(1)
      : (p.totalCuts > 0 ? `+${p.totalCuts.toFixed(1)}` : '0.0');

    return `
      <div class="scorecard-accordion-box">
        <div class="scorecard-accordion-header">
          <div class="sc-header-pills">
            <span class="sc-pill sc-pill-highlight" title="Season Average: ${p.avgScore} pts (${p.allPointsSum} total points / ${p.rounds} rounds) • Best 10 Avg: ${p.countingAvg} pts">Avg: <strong>${p.avgScore !== '-' ? `${p.avgScore} pts` : '-'}</strong></span>
            <span class="sc-pill sc-pill-money sc-pill-mobile-only" style="background: #ecfdf5; border-color: #86efac; color: #166534;" title="Combined Winnings: Sweep £${(p.sweepMoney || 0).toFixed(2)} + Magic 2s £${(p.magic2sMoney || 0).toFixed(2)}">💰 Won: <strong>£${(p.totalMoneyWon || 0).toFixed(2)}</strong></span>
            <span class="sc-pill">Rounds: <strong>${p.rounds}</strong></span>
            <span class="sc-pill sc-pill-highlight" style="white-space: nowrap;" title="Updated handicap index for next week">New HCI: <strong>${newHciDisplay}</strong></span>
            ${adHocPillHtml}
            <span class="sc-pill sc-pill-mobile-only">Total Cuts: <strong>${totalCutsDisplay}</strong></span>
          </div>
        </div>
        <div class="accordion-sub-section">
          <div class="accordion-sub-title text-center">Scores High to Low:</div>
          <div class="lb-counting-grid">
            ${scoresChipsHtml}
          </div>
        </div>
        <div class="accordion-sub-section" style="margin-top: 0.9rem;">
          <div class="accordion-sub-title text-center">Record to date:</div>
          ${fullRecordHtml}
        </div>
      </div>
    `;
  }

  /**
   * Eclectic Accordion: 18-Hole Best Scorecard Breakdown
   */
  function toggleEclecticAccordion(tr, player) {
    const tbody = tr.parentElement;
    const isOpen = tr.classList.contains('accordion-open');

    if (tbody) {
      tbody.querySelectorAll('.clickable-row.accordion-open').forEach(r => r.classList.remove('accordion-open'));
      tbody.querySelectorAll('.accordion-detail-row').forEach(d => d.remove());
    }

    if (isOpen) return;

    tr.classList.add('accordion-open');
    const detailTr = document.createElement('tr');
    detailTr.className = 'accordion-detail-row';
    const detailTd = document.createElement('td');
    detailTd.colSpan = tr.cells.length || 23;
    detailTd.innerHTML = buildEclecticAccordionHtml(player);
    detailTr.appendChild(detailTd);
    tr.after(detailTr);
  }

  /**
   * Builds the 18-Hole Eclectic dream card accordion breakdown
   * 
   * Features:
   * - Shows best Stableford points achieved on each of the 18 holes.
   * - Front 9 (OUT), Back 9 (IN), and 18-hole total points.
   * - Deducts active playing handicap strokes to display the official Nett score.
   * - Responsive view: horizontal on desktop, vertical 4-column card on mobile.
   * 
   * @param {Object} p - Prepared eclectic player object
   * @returns {string} HTML string
   */
  function buildEclecticAccordionHtml(p) {
    if (!state.course) return '';
    const holes = state.course.holes;
    const bestHoles = p.bestHoles || [];
    const bestGross = p.bestGrossHoles || [];

    const parsOut = holes.slice(0, 9).map(h => h.par);
    const parsIn = holes.slice(9, 18).map(h => h.par);
    const outPars = parsOut.reduce((a, b) => a + b, 0);
    const inPars = parsIn.reduce((a, b) => a + b, 0);
    const totPars = outPars + inPars;

    const sisOut = holes.slice(0, 9).map(h => h.si);
    const sisIn = holes.slice(9, 18).map(h => h.si);

    const ptsOut = bestHoles.slice(0, 9);
    const ptsIn = bestHoles.slice(9, 18);
    const outPts = ptsOut.reduce((a, b) => a + (b !== null ? b : 0), 0);
    const inPts = ptsIn.reduce((a, b) => a + (b !== null ? b : 0), 0);
    const totPts = outPts + inPts;

    const grossOut = bestGross.slice(0, 9);
    const grossIn = bestGross.slice(9, 18);
    const outGross = p.outGross || grossOut.reduce((a, b) => a + (b !== null ? b : 0), 0);
    const inGross = p.inGross || grossIn.reduce((a, b) => a + (b !== null ? b : 0), 0);
    const totGross = p.totGross || (outGross + inGross);

    const buildRow = (label, outArr, outTot, inArr, inTot, grandTot, isPoints = false, isGross = false) => {
      let html = `<td class="sc-label-col">${label}</td>`;
      outArr.forEach((v, idx) => {
        let content;
        if (isPoints) {
          content = renderPointChip(v);
        } else if (isGross) {
          content = (v !== undefined && v !== null && v > 0) ? renderGrossScoreChip(v, holes[idx].par) : '-';
        } else {
          content = v !== undefined && v !== null && v > 0 ? v : (v === 0 ? '0' : '-');
        }
        html += `<td class="sc-hole-col">${content}</td>`;
      });
      html += `<td class="sc-subtot-col">${outTot}</td>`;
      inArr.forEach((v, idx) => {
        let content;
        if (isPoints) {
          content = renderPointChip(v);
        } else if (isGross) {
          content = (v !== undefined && v !== null && v > 0) ? renderGrossScoreChip(v, holes[9 + idx].par) : '-';
        } else {
          content = v !== undefined && v !== null && v > 0 ? v : (v === 0 ? '0' : '-');
        }
        html += `<td class="sc-hole-col">${content}</td>`;
      });
      html += `<td class="sc-subtot-col">${inTot}</td>`;
      html += `<td class="sc-tot-col">${grandTot}</td>`;
      return `<tr>${html}</tr>`;
    };

    // Build Vertical Mobile Scorecard Table Rows for Eclectic
    let vRowsHtml = '';
    for (let h = 0; h < 18; h++) {
      const holeNum = h + 1;
      const isOut = holeNum <= 9;
      const nineClass = isOut ? 'sc-nine-out' : 'sc-nine-in';
      const parVal = holes[h].par;
      const siVal = holes[h].si;
      const pVal = bestHoles[h];
      const pointsDisplay = pVal !== null && pVal !== undefined ? renderPointChip(pVal) : '-';
      const gVal = bestGross[h];
      const grossDisplay = gVal !== null && gVal !== undefined && gVal > 0 ? renderGrossScoreChip(gVal, parVal) : '-';

      vRowsHtml += `
        <tr class="${nineClass}">
          <td class="sc-v-hole">${holeNum}</td>
          <td>${parVal}</td>
          <td style="color: var(--text-muted);">${siVal}</td>
          <td>${pointsDisplay}</td>
          <td>${grossDisplay}</td>
        </tr>
      `;

      if (holeNum === 9) {
        vRowsHtml += `
          <tr class="sc-subtot-row sc-nine-out">
            <td class="sc-v-hole">OUT</td>
            <td>${outPars}</td>
            <td>-</td>
            <td><span class="score-chip score-good">${outPts}</span></td>
            <td><strong>${outGross || '-'}</strong></td>
          </tr>
        `;
      }

      if (holeNum === 18) {
        vRowsHtml += `
          <tr class="sc-subtot-row sc-nine-in">
            <td class="sc-v-hole">IN</td>
            <td>${inPars}</td>
            <td>-</td>
            <td><span class="score-chip score-good">${inPts}</span></td>
            <td><strong>${inGross || '-'}</strong></td>
          </tr>
        `;
      }
    }

    vRowsHtml += `
      <tr class="sc-grandtot-row">
        <td class="sc-v-hole">TOTAL</td>
        <td>${totPars}</td>
        <td>-</td>
        <td><span class="score-chip score-high">${totPts}</span></td>
        <td><strong>${totGross || '-'}</strong></td>
      </tr>
    `;

    return `
      <div class="scorecard-accordion-box">
        <div class="scorecard-accordion-header" style="justify-content: flex-end; padding-bottom: 0.35rem;">
          <div class="sc-header-pills">
            <span class="sc-pill">Rounds: <strong>${p.rounds}</strong></span>
          </div>
        </div>

        <!-- Desktop Horizontal Scorecard View (> 1024px) -->
        <div class="table-responsive scorecard-horizontal-view">
          <table class="scorecard-detail-table">
            <thead>
              <tr>
                <th class="sc-label-col">Hole</th>
                <th class="sc-hole-col">1</th>
                <th class="sc-hole-col">2</th>
                <th class="sc-hole-col">3</th>
                <th class="sc-hole-col">4</th>
                <th class="sc-hole-col">5</th>
                <th class="sc-hole-col">6</th>
                <th class="sc-hole-col">7</th>
                <th class="sc-hole-col">8</th>
                <th class="sc-hole-col">9</th>
                <th class="sc-subtot-col">OUT</th>
                <th class="sc-hole-col">10</th>
                <th class="sc-hole-col">11</th>
                <th class="sc-hole-col">12</th>
                <th class="sc-hole-col">13</th>
                <th class="sc-hole-col">14</th>
                <th class="sc-hole-col">15</th>
                <th class="sc-hole-col">16</th>
                <th class="sc-hole-col">17</th>
                <th class="sc-hole-col">18</th>
                <th class="sc-subtot-col">IN</th>
                <th class="sc-tot-col">TOT</th>
              </tr>
            </thead>
            <tbody>
              ${buildRow('Par', parsOut, outPars, parsIn, inPars, totPars)}
              ${buildRow('Stroke Index', sisOut, '-', sisIn, '-', '-')}
              ${buildRow('Best Points', ptsOut, outPts, ptsIn, inPts, totPts, true)}
              ${buildRow('Best Gross', grossOut, outGross || '-', grossIn, inGross || '-', totGross || '-', false, true)}
            </tbody>
          </table>
        </div>

        <!-- Mobile Vertical Scorecard View (<= 1024px) -->
        <div class="scorecard-vertical-view">
          <div class="sc-nine-filter-toggle">
            <button type="button" class="sc-nine-btn active" data-nine="all">All 18 Holes</button>
            <button type="button" class="sc-nine-btn" data-nine="out">Front 9 (Out)</button>
            <button type="button" class="sc-nine-btn" data-nine="in">Back 9 (In)</button>
          </div>
          <table class="scorecard-vertical-table">
            <thead>
              <tr>
                <th style="width: 20%;">Hole</th>
                <th style="width: 20%;">Par</th>
                <th style="width: 20%;">SI</th>
                <th style="width: 20%;">Points</th>
                <th style="width: 20%;">Gross</th>
              </tr>
            </thead>
            <tbody>
              ${vRowsHtml}
            </tbody>
          </table>
        </div>
      </div>
    `;
  }

  /**
   * Bingo Accordion: 18-Hole Status Grid & Qualifying Scores
   */
  function toggleBingoAccordion(tr, player, holes, isNetBirdie) {
    const tbody = tr.parentElement;
    const isOpen = tr.classList.contains('accordion-open');

    if (tbody) {
      tbody.querySelectorAll('.clickable-row.accordion-open').forEach(r => r.classList.remove('accordion-open'));
      tbody.querySelectorAll('.accordion-detail-row').forEach(d => d.remove());
    }

    if (isOpen) return;

    tr.classList.add('accordion-open');
    const detailTr = document.createElement('tr');
    detailTr.className = 'accordion-detail-row';
    const detailTd = document.createElement('td');
    detailTd.colSpan = tr.cells.length || 22;
    detailTd.innerHTML = buildBingoAccordionHtml(player, holes, isNetBirdie);
    detailTr.appendChild(detailTd);
    tr.after(detailTr);
  }

  /**
   * Builds the 18-Hole Par Bingo / Net Birdies progress card
   * 
   * Features:
   * - Front 9 & Back 9 compact scorecard grids displaying the status of every hole.
   * - Shows best score achieved, round first completed, and special badges (gross 2, eagle/albatross).
   * - Displays uncompleted holes with target score needed.
   * 
   * @param {Object} p - Prepared bingo player object
   * @param {Array} holes - Course holes array
   * @param {boolean} isNetBirdie - True if Net Birdies mode, false if Gross Pars
   * @returns {string} HTML string
   */
  function buildBingoAccordionHtml(p, holes, isNetBirdie) {
    const completedCount = p.completedHoles.size;
    const remCount = 18 - completedCount;
    const modeName = isNetBirdie ? 'Net Birdies Bingo' : 'Gross Pars Bingo';

    function renderBingoHoleCard(h) {
      const par = holes[h] ? holes[h].par : 4;
      const si = holes[h] ? holes[h].si : '-';

      if (p.completedHoles.has(h)) {
        const entry = p.completedHoles.get(h);
        let chipClass = 'bingo-hit';
        let cardHitClass = 'bingo-card-item bingo-card-hit';
        const displayVal = 'X';
        const grossDesc = entry.bestGross <= entry.par - 2
          ? `Gross Eagle (${entry.bestGross})`
          : (entry.bestGross === entry.par - 1 ? `Gross Birdie (${entry.bestGross})` : `Gross ${entry.bestGross}`);
        const scoreLabel = isNetBirdie ? `Nett ${entry.nett} (${grossDesc})` : `Gross ${entry.bestGross}`;

        if (entry.isGrossBirdie || entry.isGross2) {
          chipClass += ' gross-birdie';
          cardHitClass += ' bingo-card-birdie';
        } else if (isNetBirdie) {
          if (entry.isEagleOrBetter) chipClass += ' under-par';
        } else {
          if (entry.isUnderPar) chipClass += ' under-par';
        }

        return `
          <div class="${cardHitClass}" title="Hole ${h + 1} (Par ${par}, SI ${si}): ${scoreLabel} in Week ${entry.firstWeek}">
            <div class="bingo-card-hole">${h + 1}</div>
            <div class="${chipClass}">${displayVal}</div>
            <div class="bingo-card-meta">Wk ${entry.firstWeek}</div>
          </div>
        `;
      } else {
        const targetDesc = isNetBirdie ? 'Net birdie' : `Par ${par}`;
        return `
          <div class="bingo-card-item bingo-card-miss" title="Hole ${h + 1} (Par ${par}, SI ${si}): Needs ${targetDesc}">
            <div class="bingo-card-hole">${h + 1}</div>
            <div class="bingo-miss">&nbsp;</div>
            <div class="bingo-card-meta">&nbsp;</div>
          </div>
        `;
      }
    }

    let frontNineHtml = '';
    for (let h = 0; h < 9; h++) {
      frontNineHtml += renderBingoHoleCard(h);
    }

    let backNineHtml = '';
    for (let h = 9; h < 18; h++) {
      backNineHtml += renderBingoHoleCard(h);
    }

    return `
      <div class="scorecard-accordion-box">
        <div class="scorecard-accordion-header" style="justify-content: flex-end; padding-bottom: 0.35rem;">
          <div class="sc-header-pills">
            <span class="sc-pill">Rounds: <strong>${p.roundsPlayed}</strong></span>
          </div>
        </div>
        <div class="accordion-sub-section">
          <div class="bingo-nine-block">
            <div class="bingo-nine-title">Front 9</div>
            <div class="bingo-nine-grid">
              ${frontNineHtml}
            </div>
          </div>
          <div class="bingo-nine-block" style="margin-top: 0.65rem;">
            <div class="bingo-nine-title">Back 9</div>
            <div class="bingo-nine-grid">
              ${backNineHtml}
            </div>
          </div>
        </div>
      </div>
    `;
  }

  /**
   * Last Man Standing Accordion: Weekly Survival Record & Elimination Log
   */
  function toggleLastManAccordion(tr, player, cfg, totalWeeks) {
    const tbody = tr.parentElement;
    const isOpen = tr.classList.contains('accordion-open');

    if (tbody) {
      tbody.querySelectorAll('.clickable-row.accordion-open').forEach(r => r.classList.remove('accordion-open'));
      tbody.querySelectorAll('.accordion-detail-row').forEach(d => d.remove());
    }

    if (isOpen) return;

    tr.classList.add('accordion-open');
    const detailTr = document.createElement('tr');
    detailTr.className = 'accordion-detail-row';
    const detailTd = document.createElement('td');
    detailTd.colSpan = tr.cells.length || (4 + totalWeeks);
    detailTd.innerHTML = buildLastManAccordionHtml(player, cfg, totalWeeks);
    detailTr.appendChild(detailTd);
    tr.after(detailTr);
  }

  /**
   * Builds the Last Man Standing accordion showing weekly survival history
   * 
   * Features:
   * - Shows target hole played, gross score, and Stableford points earned.
   * - Visual chips for Pass (green check), Missed with life saved (yellow heart),
   *   Out on points (red score), and Out on lives (skull).
   * - Displays remaining lives and elimination reason if knocked out.
   * 
   * @param {Object} player - Last man player object
   * @param {Object} cfg - Active last man config
   * @param {number} totalWeeks - Total number of competition rounds
   * @returns {string} HTML string
   */
  function buildLastManAccordionHtml(player, cfg, totalWeeks) {
    let historyCardsHtml = '';
    for (let w = 1; w <= totalWeeks; w++) {
      const targetHole = getTargetHoleForWeek(w, cfg.holeOrder);
      const targetSI = targetHole ? targetHole.si : '-';
      const holeNum = targetHole ? targetHole.hole : '-';
      const holePar = targetHole ? targetHole.par : '-';

      const res = player.weeklyResults.get(w);
      if (!res || res.isPastElimination || res.isPostComp) {
        historyCardsHtml += `
          <div class="lastman-week-card unplayed" title="Week ${w}: Not in competition">
            <span class="lm-wk">Wk ${w}</span>
            <span class="lm-hole-info">H${holeNum}</span>
            <span class="lm-pts"><span class="score-chip score-empty">-</span></span>
            <span class="lm-status-text">-</span>
          </div>
        `;
      } else if (res.played) {
        const isPassed = !res.isEliminated;
        const badgeClass = isPassed ? 'lm-survived' : 'lm-elim';
        const statusText = isPassed ? 'Passed ✅' : 'Out 💀';
        const chipClass = isPassed ? 'score-good' : 'score-low';
        historyCardsHtml += `
          <div class="lastman-week-card ${badgeClass}" title="Week ${w}: Hole ${holeNum} (Par ${holePar}, SI ${targetSI}) • Gross ${res.gross} &rarr; ${res.points} pts">
            <span class="lm-wk">Wk ${w}</span>
            <span class="lm-hole-info">H${holeNum}</span>
            <span class="lm-pts"><span class="score-chip ${chipClass}">${res.points}</span></span>
            <span class="lm-status-text">${statusText}</span>
          </div>
        `;
      } else {
        if (res.status === 'life_used') {
          historyCardsHtml += `
            <div class="lastman-week-card lm-life-used" title="Week ${w}: Missed week • Used 1 life (${res.livesLeft} left)">
              <span class="lm-wk">Wk ${w}</span>
              <span class="lm-hole-info">H${holeNum}</span>
              <span class="lm-pts"><span class="score-chip score-warn">💔</span></span>
              <span class="lm-status-text">Life (${res.livesLeft}❤️)</span>
            </div>
          `;
        } else {
          historyCardsHtml += `
            <div class="lastman-week-card lm-elim" title="Week ${w}: Missed week with 0 lives remaining • Eliminated">
              <span class="lm-wk">Wk ${w}</span>
              <span class="lm-hole-info">H${holeNum}</span>
              <span class="lm-pts"><span class="score-chip score-bad">💀</span></span>
              <span class="lm-status-text">Out (0❤️)</span>
            </div>
          `;
        }
      }
    }

    return `
      <div class="scorecard-accordion-box">
        ${player.eliminationReason ? `<div style="font-size:0.82rem; color:#b91c1c; font-weight:600; margin-bottom:0.6rem;">${escapeHtml(player.eliminationReason)}</div>` : ''}
        <div class="accordion-sub-section">
          <div class="accordion-sub-title">Weekly Survival History:</div>
          <div class="lastman-weeks-grid">
            ${historyCardsHtml}
          </div>
        </div>
      </div>
    `;
  }

  /**
   * Last Man Standing Calculation Engine
   * Rules:
   * - Winter League members only (inLeague: true)
   * - Week 1 starts on hole with SI 18.
   * - Players need >= 2 Stableford points on active hole to proceed.
   * - < 2 points on active hole = eliminated.
   * - Week 2 = SI 17, Week 3 = SI 16, ..., Week 18 = SI 1.
   * - Cycles back if competition goes beyond 18 weeks (Week 19 = SI 18, Week 20 = SI 17, etc.)
   * - Target SI for Week w: 18 - ((w - 1) % 18).
   * - Players get 3 lives that save them if they don't play that week:
   *   - 1st missed week: 2 lives left (saved)
   *   - 2nd missed week: 1 life left (saved)
   *   - 3rd missed week: 0 lives left (saved)
   *   - 4th missed week: eliminated (0 lives remaining)
   * - Winner is the last man standing.
   * - If all remaining players eliminated in the same week, joint winners.
   */
  /**
   * Helper: Normalize hole ordering configuration key
   * Supported options: 'si_desc' (SI 18 - SI 1), 'si_asc' (SI 1 - SI 18), 'hole_asc' (Hole 1 - Hole 18), 'hole_desc' (Hole 18 - Hole 1)
   */
  function normalizeHoleOrder(val) {
    if (!val) return 'si_desc';
    const s = String(val).toLowerCase().replace(/\s+/g, '');
    if (s.includes('18-1') || s.includes('18to1') || s.includes('desc')) {
      if (s.includes('hole')) return 'hole_desc';
      return 'si_desc';
    }
    if (s.includes('1-18') || s.includes('1to18') || s.includes('asc')) {
      if (s.includes('hole')) return 'hole_asc';
      return 'si_asc';
    }
    if (['si_desc', 'si_asc', 'hole_asc', 'hole_desc'].includes(val)) return val;
    return 'si_desc';
  }

  /**
   * Helper: Resolve active target hole for a given competition week based on progression order
   */
  function getTargetHoleForWeek(w, holeOrder) {
    if (!state.course || !state.course.holes || state.course.holes.length === 0) return null;
    const step = (w - 1) % 18;
    const order = normalizeHoleOrder(holeOrder);
    switch (order) {
      case 'si_asc': { // SI 1 - SI 18
        const targetSI = 1 + step;
        return state.course.holes.find(h => h.si === targetSI) || null;
      }
      case 'hole_asc': { // Hole 1 - Hole 18
        const targetHoleNum = 1 + step;
        return state.course.holes.find(h => h.hole === targetHoleNum) || null;
      }
      case 'hole_desc': { // Hole 18 - Hole 1
        const targetHoleNum = 18 - step;
        return state.course.holes.find(h => h.hole === targetHoleNum) || null;
      }
      case 'si_desc': // SI 18 - SI 1 (default)
      default: {
        const targetSI = 18 - step;
        return state.course.holes.find(h => h.si === targetSI) || null;
      }
    }
  }

  /**
   * Sync Last Man settings controls with active config
   */
  function syncLastManSettingsControls() {
    const cfg = state.lastmanConfig || {};
    if (elements.lastmanCfgPoints && cfg.pointsToSurvive !== undefined) {
      elements.lastmanCfgPoints.value = String(cfg.pointsToSurvive);
    }
    if (elements.lastmanCfgOrder && cfg.holeOrder) {
      elements.lastmanCfgOrder.value = normalizeHoleOrder(cfg.holeOrder);
    }
    if (elements.lastmanCfgEligibility && cfg.eligibility) {
      elements.lastmanCfgEligibility.value = String(cfg.eligibility);
    }
    if (elements.lastmanCfgLives && cfg.initialLives !== undefined) {
      elements.lastmanCfgLives.value = String(cfg.initialLives);
    }
    if (elements.lastmanCfgHideUnplayed && cfg.hideUnplayedEliminations !== undefined) {
      elements.lastmanCfgHideUnplayed.checked = Boolean(cfg.hideUnplayedEliminations);
    }
    if (elements.lastmanSettingsBar) {
      const hideSettings = Boolean(cfg.hideCompetitionSettings || cfg.hideSettingsBox || cfg.hideSettings);
      elements.lastmanSettingsBar.style.display = hideSettings ? 'none' : '';
    }
  }

  /**
   * Sync Eclectic settings controls with active config
   */
  function syncEclecticSettingsControls() {
    const cfg = state.eclecticConfig || DEFAULT_ECLECTIC_CONFIG;
    state.eclecticScoringMode = cfg.winner || 'total';
    if (elements.eclecticScoringMode) {
      elements.eclecticScoringMode.value = state.eclecticScoringMode;
    }
    const winnerFilterGroup = document.getElementById('eclectic-winner-filter-group');
    if (winnerFilterGroup) {
      winnerFilterGroup.style.display = cfg.hideWinnerDropdown ? 'none' : 'flex';
    }
    if (elements.eclecticHideNonLeague) {
      elements.eclecticHideNonLeague.checked = (typeof cfg.hideNonMembers === 'boolean') ? cfg.hideNonMembers : true;
    }
  }

  /**
   * Sync Bingo settings controls with active config
   */
  function syncBingoSettingsControls() {
    const cfg = state.bingoConfig || DEFAULT_BINGO_CONFIG;
    const winnerMode = normalizeBingoWinner(cfg.winner || cfg.mode || 'nett');
    state.bingoMode = winnerMode;

    const hideMode = Boolean(cfg.hideModeOptions || cfg.hideModeToggle || cfg.hideWinnerOptions);
    if (elements.bingoModeToggleGroup) {
      elements.bingoModeToggleGroup.style.display = hideMode ? 'none' : 'inline-flex';
      elements.bingoModeToggleGroup.classList.toggle('is-hidden', hideMode);
    }

    if (elements.btnBingoModeGross && elements.btnBingoModeNett) {
      if (winnerMode === 'nett') {
        elements.btnBingoModeNett.classList.add('active');
        elements.btnBingoModeGross.classList.remove('active');
      } else {
        elements.btnBingoModeGross.classList.add('active');
        elements.btnBingoModeNett.classList.remove('active');
      }
    }

    // Eligibility configuration & visibility
    const elMode = (cfg.eligibility === 'all' || cfg.eligibility === 'open') ? 'all' : 'league';
    state.parbingoEligibility = elMode;
    if (elements.parbingoFilterEligibility) {
      elements.parbingoFilterEligibility.value = elMode;
    }

    const hideEligibility = (typeof cfg.hideEligibility === 'boolean')
      ? cfg.hideEligibility
      : (typeof cfg.showEligibility === 'boolean' ? !cfg.showEligibility : Boolean(cfg.hideEligibilityFilter || cfg.hideEligibilityDropdown));
    const elGroup = elements.parbingoEligibilityGroup || (elements.parbingoFilterEligibility ? elements.parbingoFilterEligibility.closest('.filter-group') : null);
    if (elGroup) {
      elGroup.style.display = hideEligibility ? 'none' : 'inline-flex';
      elGroup.classList.toggle('is-hidden', hideEligibility);
    }
  }

  function normalizeBingoWinner(val) {
    if (!val) return 'nett';
    const s = String(val).toLowerCase().trim();
    if (s.includes('gross') || s === 'par') return 'gross';
    return 'nett';
  }

  /**
   * Last Man Standing Competition Engine
   * 
   * How Last Man Standing Works:
   * 1. Sudden-Death Survival Format:
   *    - Every entrant starts alive with a set number of "lives" (default 3 lives).
   *    - In each competition week, a single target hole is designated as the active challenge.
   * 2. Hole Progression Order (Default: SI 18 down to SI 1):
   *    - Week 1 = Stroke Index 18 (easiest handicap hole)
   *    - Week 2 = Stroke Index 17, Week 3 = Stroke Index 16, ..., down to Week 18 = Stroke Index 1.
   *    - If the competition continues beyond Week 18, it cycles back (Week 19 = SI 18, Week 20 = SI 17).
   * 3. Weekly Survival Criteria:
   *    - A player who plays must score >= minPoints (default 2 Stableford points) on that week's
   *      designated target hole to SURVIVE.
   *    - If the player scores < 2 points on the target hole, they are ELIMINATED immediately.
   * 4. 3 Lives System (Absence Protection):
   *    - If a currently alive player does NOT participate in a round, they expend 1 life:
   *      - 1st missed round: 2 lives remaining (Survives)
   *      - 2nd missed round: 1 life remaining (Survives)
   *      - 3rd missed round: 0 lives remaining (Survives on final life)
   *      - 4th missed round: ELIMINATED (exhausted all lives)
   * 5. Winner Determination:
   *    - If exactly 1 player remains alive at the end of a round, they are crowned Champion.
   *    - If all remaining alive players are eliminated in the exact same week, they are declared
   *      Joint Winners.
   * 
   * @returns {Object} Competition summary: players, winners, counts, and active configuration
   */
  function calculateLastManStanding(asOfWeek) {
    if (!state.course || !state.course.holes) {
      return {
        players: [],
        competitionEnded: false,
        winningWeek: null,
        winners: [],
        aliveCount: 0,
        eliminatedCount: 0,
        totalCount: 0,
        simulatedWeek: 0,
        config: { minPoints: 2, initialLives: 3, eligibility: 'league', holeOrder: 'si_desc' }
      };
    }

    // Step 1: Read active configuration from UI controls (falling back to config/lastman.json)
    const cfg = state.lastmanConfig || {};
    const minPoints = elements.lastmanCfgPoints && elements.lastmanCfgPoints.value
      ? parseInt(elements.lastmanCfgPoints.value, 10)
      : (cfg.pointsToSurvive !== undefined ? cfg.pointsToSurvive : 2);

    const eligibility = elements.lastmanCfgEligibility && elements.lastmanCfgEligibility.value
      ? elements.lastmanCfgEligibility.value
      : (cfg.eligibility || 'league');

    const initialLives = elements.lastmanCfgLives && elements.lastmanCfgLives.value !== ""
      ? parseInt(elements.lastmanCfgLives.value, 10)
      : (cfg.initialLives !== undefined ? cfg.initialLives : 3);

    const rawOrder = elements.lastmanCfgOrder && elements.lastmanCfgOrder.value
      ? elements.lastmanCfgOrder.value
      : (cfg.holeOrder || 'si_desc');
    const holeOrder = normalizeHoleOrder(rawOrder);

    // Step 2: Establish entrant field (League only or Open to all)
    const allMembers = Array.from(state.processedMembers.values());
    const entrants = eligibility === 'all'
      ? allMembers
      : allMembers.filter(p => p.inLeague);

    // Step 3: Initialize tracking status for every entrant
    const players = entrants.map(m => {
      const currentHCI = getPlayerCurrentHci(m.memberId);
      const playingStrokes = calculatePlayingHandicap(currentHCI, state.course);
      return {
        memberId: m.memberId,
        name: m.name,
        surname: getSurname(m.name),
        currentHCI: currentHCI,
        playingStrokes: playingStrokes,
        lives: initialLives,
        status: 'alive', // 'alive', 'winner', 'joint-winner', 'eliminated'
        eliminatedWeek: null,
        eliminationReason: null,
        weeklyResults: new Map()
      };
    });

    let competitionEnded = false;
    let winningWeek = null;
    let winners = [];

    const maxAvailableWeek = state.weeksData.length;
    const targetWeek = (asOfWeek !== undefined && asOfWeek !== null && asOfWeek >= 1 && asOfWeek <= maxAvailableWeek)
      ? asOfWeek
      : (state.lastmanWeek || state.latestWeek || maxAvailableWeek);

    // Step 4: Simulate each competition week chronologically up to targetWeek
    for (let w = 1; w <= targetWeek; w++) {
      const targetHole = getTargetHoleForWeek(w, holeOrder);
      const targetSI = targetHole ? targetHole.si : '-';
      const holeIdx = targetHole ? targetHole.hole - 1 : 0;

      // Alive players entering week w
      const aliveEntering = players.filter(p => p.status === 'alive');

      if (competitionEnded) {
        // Competition already finished in earlier week
        players.forEach(p => {
          if (!p.weeklyResults.has(w)) {
            p.weeklyResults.set(w, { isPostComp: true });
          }
        });
        continue;
      }

      // Evaluate each currently alive player
      aliveEntering.forEach(p => {
        const rawPlayer = state.processedMembers.get(p.memberId);
        const round = rawPlayer ? rawPlayer.weeklyRounds.get(w) : null;

        if (round) {
          const gross = round.grossScores ? round.grossScores[holeIdx] : 0;
          const pts = (round.holePoints && round.holePoints[holeIdx] !== undefined)
            ? round.holePoints[holeIdx]
            : 0;

          if (pts >= minPoints) {
            // Survives
            p.weeklyResults.set(w, {
              played: true,
              gross: gross,
              points: pts,
              livesLeft: p.lives,
              status: 'survived',
              isEliminated: false
            });
          } else {
            // Eliminated by score
            p.status = 'eliminated';
            p.eliminationType = 'score';
            p.eliminatedWeek = w;
            p.eliminationReason = `Scored ${pts} pt(s) on Hole ${targetHole ? targetHole.hole : '-'} (Par ${targetHole ? targetHole.par : '-'}, SI ${targetSI})`;
            p.weeklyResults.set(w, {
              played: true,
              gross: gross,
              points: pts,
              livesLeft: p.lives,
              status: 'eliminated_score',
              isEliminated: true
            });
          }
        } else {
          // Did not play round
          if (p.lives > 0) {
            p.lives--;
            p.weeklyResults.set(w, {
              played: false,
              gross: null,
              points: null,
              livesLeft: p.lives,
              status: 'life_used',
              isEliminated: false
            });
          } else {
            // Eliminated - out of lives
            p.status = 'eliminated';
            p.eliminationType = 'lives';
            p.eliminatedWeek = w;
            p.eliminationReason = initialLives > 0
              ? `Exhausted ${initialLives} lives (missed Week ${w})`
              : `Missed Week ${w} (0 lives competition)`;
            p.weeklyResults.set(w, {
              played: false,
              gross: null,
              points: null,
              livesLeft: 0,
              status: 'eliminated_lives',
              isEliminated: true
            });
          }
        }
      });

      // Mark previously eliminated players for this week
      players.forEach(p => {
        if (!p.weeklyResults.has(w)) {
          p.weeklyResults.set(w, { isPastElimination: true });
        }
      });

      // Check survivors after this week
      const aliveAfter = players.filter(p => p.status === 'alive');

      if (aliveAfter.length === 1) {
        competitionEnded = true;
        winningWeek = w;
        aliveAfter[0].status = 'winner';
        winners = [aliveAfter[0]];
      } else if (aliveAfter.length === 0) {
        competitionEnded = true;
        winningWeek = w;
        aliveEntering.forEach(p => {
          p.status = 'joint-winner';
        });
        winners = [...aliveEntering];
      }
    }

    // Determine rounds actually played before elimination
    players.forEach(p => {
      let playedCount = 0;
      p.weeklyResults.forEach(r => {
        if (r && r.played) playedCount++;
      });
      p.roundsPlayed = playedCount;
      p.neverPlayedBeforeElim = (p.status === 'eliminated' && p.eliminationType === 'lives' && playedCount === 0);
    });

    // Sort players for display:
    // 1. Alive / Winners first
    // 2. Alive players sorted alphabetically by name
    // 3. Eliminated players:
    //    a) Survived longer first (eliminatedWeek DESC)
    //    b) Within the same eliminated week:
    //       Players who played but did not score FIRST (eliminationType === 'score'),
    //       followed by players who were eliminated because they didn't play (eliminationType === 'lives')
    //    c) Alphabetically by name
    players.sort((a, b) => {
      const isWinA = a.status === 'winner' || a.status === 'joint-winner';
      const isWinB = b.status === 'winner' || b.status === 'joint-winner';
      if (isWinA && !isWinB) return -1;
      if (!isWinA && isWinB) return 1;

      const isAliveA = a.status === 'alive';
      const isAliveB = b.status === 'alive';
      if (isAliveA && !isAliveB) return -1;
      if (!isAliveA && isAliveB) return 1;

      // Alive: sort by name A-Z
      if (isAliveA && isAliveB) {
        return a.name.localeCompare(b.name);
      }

      // Eliminated:
      // Sort by eliminatedWeek descending (survived longer is higher)
      if (b.eliminatedWeek !== a.eliminatedWeek) {
        return (b.eliminatedWeek || 0) - (a.eliminatedWeek || 0);
      }

      // For the same eliminated week:
      // Show players who played but did not score FIRST ('score'),
      // then players who were eliminated because they didn't play ('lives')
      const isPlayedA = a.eliminationType === 'score';
      const isPlayedB = b.eliminationType === 'score';
      if (isPlayedA && !isPlayedB) return -1;
      if (!isPlayedA && isPlayedB) return 1;

      return a.name.localeCompare(b.name);
    });

    const aliveCount = players.filter(p => p.status === 'alive' || p.status === 'winner' || p.status === 'joint-winner').length;
    const eliminatedCount = players.length - aliveCount;

    return {
      players,
      competitionEnded,
      winningWeek,
      winners,
      aliveCount,
      eliminatedCount,
      totalCount: players.length,
      unplayedElimCount: players.filter(p => p.neverPlayedBeforeElim).length,
      simulatedWeek: targetWeek,
      config: {
        minPoints,
        eligibility,
        initialLives,
        holeOrder
      }
    };
  }

  /**
   * Populate Last Man Standing Week Dropdown and sync Prev/Next buttons
   */
  function populateLastManWeekSelector() {
    if (!elements.lastmanWeekSelect) return;
    elements.lastmanWeekSelect.innerHTML = '';
    if (state.weeksData.length === 0) {
      const opt = document.createElement('option');
      opt.value = 0;
      opt.textContent = 'No weeks recorded';
      elements.lastmanWeekSelect.appendChild(opt);
      return;
    }

    const currentWeek = state.lastmanWeek || state.latestWeek;
    state.weeksData.forEach(w => {
      const opt = document.createElement('option');
      opt.value = w.weekNum;
      opt.textContent = `Week ${w.weekNum}`;
      if (w.weekNum === currentWeek) {
        opt.selected = true;
      }
      elements.lastmanWeekSelect.appendChild(opt);
    });

    updateLastManNavButtons();
  }

  function updateLastManNavButtons() {
    const currentWeek = state.lastmanWeek || state.latestWeek;
    if (elements.btnLastmanPrev) {
      elements.btnLastmanPrev.disabled = currentWeek <= 1;
    }
    if (elements.btnLastmanNext) {
      elements.btnLastmanNext.disabled = currentWeek >= state.latestWeek;
    }
  }

  /**
   * View 5: Last Man Standing View Renderer
   */
  function renderLastManView() {
    if (!elements.lastmanBanner || !elements.lastmanTbody || !elements.lastmanTheadTr) return;

    populateLastManWeekSelector();
    updateLastManNavButtons();

    if (elements.lastmanSettingsBar) {
      const hideSettings = Boolean(state.lastmanConfig && (state.lastmanConfig.hideCompetitionSettings || state.lastmanConfig.hideSettingsBox || state.lastmanConfig.hideSettings));
      elements.lastmanSettingsBar.style.display = hideSettings ? 'none' : '';
    }

    const asOfWeek = state.lastmanWeek || state.latestWeek;
    const data = calculateLastManStanding(asOfWeek);
    const totalWeeks = data.simulatedWeek || asOfWeek;
    const cfg = data.config;
    const eligLabel = cfg.eligibility === 'all' ? 'All Club Members' : 'Winter League Only';

    const livesLabel = `${cfg.initialLives} ${cfg.initialLives === 1 ? 'life' : 'lives'}`;
    const orderLabels = {
      si_desc: 'SI 18 - SI 1',
      si_asc: 'SI 1 - SI 18',
      hole_asc: 'Hole 1 - Hole 18',
      hole_desc: 'Hole 18 - Hole 1'
    };
    const orderLabel = orderLabels[cfg.holeOrder] || 'SI 18 - SI 1';

    // Update subtitle from tabs.json configuration
    if (elements.lastmanSubtitle) {
      elements.lastmanSubtitle.innerHTML = formatInfoTextHtml(getResolvedTabInfoText('tab-lastman', { weekNum: asOfWeek, data, totalWeeks }));
    }

    // 1. Render Banner
    const hideBanner = Boolean(state.lastmanConfig && (state.lastmanConfig.hideBanner || state.lastmanConfig.hideInfoSection));
    if (elements.lastmanBanner) {
      elements.lastmanBanner.style.display = hideBanner ? 'none' : '';
    }

    if (data.competitionEnded) {
      if (data.winners.length === 1) {
        const w = data.winners[0];
        elements.lastmanBanner.innerHTML = `
          <div class="lastman-banner-winner">
            <div class="lastman-banner-icon">🏆</div>
            <div>
              <div class="lastman-banner-title">Winner: ${escapeHtml(w.name)} ${formatPlayerHci(w.currentHCI, w.playingStrokes)}</div>
              <div class="lastman-banner-sub">Crowned Last Man Standing in Week ${data.winningWeek}! (Rules: ≥ ${cfg.minPoints} pt(s) to qualify • ${livesLabel} • ${orderLabel} • ${eligLabel})</div>
            </div>
          </div>
        `;
      } else {
        elements.lastmanBanner.innerHTML = `
          <div class="lastman-banner-winner">
            <div class="lastman-banner-icon">🤝</div>
            <div>
              <div class="lastman-banner-title">Joint Winners: ${data.winners.map(w => `${escapeHtml(w.name)} ${formatPlayerHci(w.currentHCI, w.playingStrokes)}`).join(', ')}</div>
              <div class="lastman-banner-sub">Simultaneous elimination in Week ${data.winningWeek} — Joint Champions! (Rules: ≥ ${cfg.minPoints} pt(s) to qualify • ${livesLabel} • ${orderLabel} • ${eligLabel})</div>
            </div>
          </div>
        `;
      }
    } else {
      const activeHole = totalWeeks > 0
        ? getTargetHoleForWeek(totalWeeks, cfg.holeOrder)
        : getTargetHoleForWeek(1, cfg.holeOrder);

      const statusTitle = (totalWeeks < state.latestWeek)
        ? `⚔️ Standings after Round ${totalWeeks} (of ${state.latestWeek})`
        : `⚔️ In Progress (Round ${totalWeeks})`;

      elements.lastmanBanner.innerHTML = `
        <div class="lastman-banner-active">
          <div class="lastman-banner-stat">
            <span class="lastman-stat-label">Competition Status</span>
            <span class="lastman-stat-val text-success">${statusTitle}</span>
          </div>
          <div class="lastman-banner-stat">
            <span class="lastman-stat-label">Active Rules</span>
            <span class="lastman-stat-val">≥ ${cfg.minPoints} pt(s) • ${livesLabel} • ${orderLabel} • ${eligLabel}</span>
          </div>
          <div class="lastman-banner-stat">
            <span class="lastman-stat-label">Current Round Hole</span>
            <span class="lastman-stat-val">Hole ${activeHole ? activeHole.hole : '-'} (Par ${activeHole ? activeHole.par : '-'}, SI ${activeHole ? activeHole.si : '-'})</span>
          </div>
          <div class="lastman-banner-stat">
            <span class="lastman-stat-label">Still Standing</span>
            <span class="lastman-stat-val text-success">${data.aliveCount} / ${data.totalCount} Players</span>
          </div>
          <div class="lastman-banner-stat">
            <span class="lastman-stat-label">Eliminated</span>
            <span class="lastman-stat-val text-danger">${data.eliminatedCount} Players</span>
          </div>
        </div>
      `;
    }

    // 2. Render Table Header
    // Note: Position column removed per requirement. Showing all 18 scheduled holes by default.
    let theadHtml = `
      <th class="sticky-col-name player-name-col" style="width: 260px;"><span class="th-full">Player Name</span><span class="th-short">Player</span></th>
      <th class="text-center lastman-status-col" style="width: 95px;">Status</th>
    `;

    // Render all 18 holes across the schedule
    const displayHolesCount = 18;
    for (let w = 1; w <= displayHolesCount; w++) {
      const targetHole = getTargetHoleForWeek(w, cfg.holeOrder);
      const targetSI = targetHole ? targetHole.si : '-';
      const holeNum = targetHole ? targetHole.hole : '-';
      const holePar = targetHole ? targetHole.par : '-';
      const isPastOrCurrent = w <= totalWeeks;
      theadHtml += `
        <th class="text-center lastman-week-col ${!isPastOrCurrent ? 'lastman-future-col' : ''}" title="Round ${w}: Hole ${holeNum} (Par ${holePar}, Stroke Index ${targetSI})">
          <div class="lastman-col-hole-head">${holeNum}</div>
        </th>
      `;
    }

    elements.lastmanTheadTr.innerHTML = theadHtml;

    // 3. Filter Players
    const query = (elements.lastmanSearch ? elements.lastmanSearch.value : '').trim().toLowerCase();
    const hideUnplayed = elements.lastmanCfgHideUnplayed
      ? elements.lastmanCfgHideUnplayed.checked
      : Boolean(state.lastmanConfig.hideUnplayedEliminations);

    let filtered = data.players;

    if (hideUnplayed) {
      filtered = filtered.filter(p => !p.neverPlayedBeforeElim);
    }

    if (query) {
      filtered = filtered.filter(p => p.name.toLowerCase().includes(query));
    }

    // 4. Render Table Body
    if (filtered.length === 0) {
      elements.lastmanTbody.innerHTML = `
        <tr>
          <td colspan="${2 + displayHolesCount}" class="text-center" style="padding: 2rem; color: var(--text-muted);">
            No players found matching current filters.
          </td>
        </tr>
      `;
      return;
    }

    elements.lastmanTbody.innerHTML = '';
    filtered.forEach((player) => {
      const statusBadge = player.status === 'winner'
        ? '<span class="lm-status-chip lm-winner">Winner 👑</span>'
        : (player.status === 'joint-winner'
            ? '<span class="lm-status-chip lm-joint">Joint 🤝</span>'
            : (player.status === 'alive'
                ? `<span class="lm-status-chip lm-alive" title="${player.lives} lives remaining">Alive ✅${cfg.initialLives > 0 ? ` (${player.lives}❤️)` : ''}</span>`
                : `<span class="lm-status-chip lm-elim" title="${escapeHtml(player.eliminationReason || '')}">Wk ${player.eliminatedWeek || '-'} 💀</span>`));

      let weekCellsHtml = '';
      for (let w = 1; w <= displayHolesCount; w++) {
        const targetHole = getTargetHoleForWeek(w, cfg.holeOrder);
        const targetSI = targetHole ? targetHole.si : '-';
        const holeNum = targetHole ? targetHole.hole : '-';
        const holePar = targetHole ? targetHole.par : '-';

        if (w > totalWeeks) {
          // Future unplayed round
          weekCellsHtml += `<td class="text-center lastman-week-col lastman-cell-future" title="Round ${w}: Hole ${holeNum} (Scheduled)">·</td>`;
          continue;
        }

        const res = player.weeklyResults.get(w);
        if (!res || res.isPastElimination || res.isPostComp) {
          weekCellsHtml += `<td class="text-center lastman-cell-dash">-</td>`;
        } else if (res.played) {
          const cellTitle = res.isEliminated
            ? `Eliminated: Scored ${res.points} pt(s) on Hole ${holeNum} (Par ${holePar}, SI ${targetSI}) - Gross ${res.gross}`
            : `Hole ${holeNum} (Par ${holePar}, SI ${targetSI}): Gross ${res.gross} &rarr; ${res.points} pts`;
          weekCellsHtml += `<td class="text-center lastman-week-col" title="${escapeHtml(cellTitle)}">${renderPointChip(res.points)}</td>`;
        } else {
          // Missed week
          if (res.status === 'life_used') {
            weekCellsHtml += `
              <td class="text-center lastman-week-col">
                <span class="lastman-life-used" title="Missed Week ${w}: Used a life (${res.livesLeft} remaining)">💔</span>
              </td>
            `;
          } else {
            const outTitle = cfg.initialLives > 0
              ? `Missed Week ${w} with 0 lives remaining: Eliminated`
              : `Missed Week ${w} (0 lives competition): Eliminated`;
            weekCellsHtml += `
              <td class="text-center lastman-week-col">
                <span class="lastman-life-out" title="${escapeHtml(outTitle)}">💔</span>
              </td>
            `;
          }
        }
      }

      const tr = document.createElement('tr');
      tr.className = 'clickable-row' + (player.status === 'eliminated' ? ' lastman-row-eliminated' : '');
      tr.title = (player.eliminationReason ? player.eliminationReason + ' • ' : '') + 'Click to view survival log';
      tr.innerHTML = `
        <td class="sticky-col-name player-name-cell">${escapeHtml(player.name)} <span class="player-hci">${formatPlayerHci(player.currentHCI, player.playingStrokes)}</span></td>
        <td class="text-center lastman-status-col">${statusBadge}</td>
        ${weekCellsHtml}
      `;

      tr.addEventListener('click', () => {
        toggleLastManAccordion(tr, player, cfg, totalWeeks);
      });

      elements.lastmanTbody.appendChild(tr);
    });
  }

  /**
   * Bingo Competition Engine (Gross Pars & Net Birdies)
   * 
   * How Bingo Works:
   * 1. Dual Scoring Modes:
   *    - 'gross' (Gross Pars Mode):
   *      A hole is marked off ("hit") when the player registers a gross score equal to or
   *      better than the hole's par (gross > 0 and gross <= hole.par).
   *    - 'nett' (Net Birdies Mode):
   *      A hole is marked off ("hit") when the player registers a nett birdie or better
   *      (gross > 0 and (gross - strokes) <= hole.par - 1, or Stableford points >= 3).
   * 2. Champion / Winner Determination:
   *    - The first player to complete all 18 holes of the course is crowned Champion.
   *    - If multiple players finish in the same round, the player who achieved it in fewer
   *      total rounds played wins the tiebreaker.
   * 3. Leaderboard Ranking Hierarchy:
   *    - Tier 1: Players who achieved 18/18 Bingo (sorted by earliest week won, then fewest rounds taken).
   *    - Tier 2: Players still in progress (sorted by most holes hit DESC, then fewest rounds played ASC).
   *    - Tier 3: Unplayed players (0 rounds) placed at the bottom.
   * 4. Scorecard Accordion:
   *    - Clicking any row expands their full interactive 18-hole qualifying matrix card.
   * 
   * @param {number|null} asOfWeek - Week to compute standings up to (supports historical analysis)
   * @param {string} eligibility - 'league' (Winter League members only) or 'all' (Open to all club members)
   * @param {string} mode - 'gross' or 'nett'
   * @returns {Object} Complete bingo results: player ranking list, champion, and field metrics
   */
  function calculateParBingo(asOfWeek, eligibility, mode) {
    if (!state.course || !state.course.holes || state.course.holes.length === 0) {
      return { players: [], winner: null, totalEntrants: 0, mode: 'gross' };
    }

    const currentMode = mode || state.bingoMode || 'gross';
    const isNetBirdie = currentMode === 'nett';
    const holes = state.course.holes;
    const allMembers = Array.from(state.processedMembers.values());
    const entrants = (eligibility === 'all')
      ? allMembers
      : allMembers.filter(m => m.inLeague);

    const targetWeek = asOfWeek !== undefined && asOfWeek !== null ? asOfWeek : (state.parbingoWeek || state.latestWeek);

    // Initialize player tracking
    const playerTrackers = entrants.map(m => {
      let cutsPriorToTarget = 0.0;
      if (m.weeklyCuts) {
        m.weeklyCuts.forEach((cutVal, w) => {
          if (w < targetWeek && cutVal !== null && cutVal !== undefined) {
            cutsPriorToTarget += cutVal;
          }
        });
      }
      const isCurrentLatest = targetWeek === (state.latestWeek || 1);
      const adHocTarget = getAdHocCutForPlayer(m.memberId, targetWeek);
      const adHocNext = isCurrentLatest && targetWeek < 20 ? getAdHocCutForPlayer(m.memberId, targetWeek + 1) : 0;
      const adHocEffective = adHocNext !== 0 ? adHocNext : adHocTarget;

      let cutsUpToTarget = cutsPriorToTarget;
      const thisCut = m.weeklyCuts ? m.weeklyCuts.get(targetWeek) : null;
      if (thisCut !== null && thisCut !== undefined) {
        cutsUpToTarget = round1(cutsUpToTarget + thisCut);
      }
      const activeHCI = round1(m.origHCI + cutsUpToTarget + adHocEffective);
      const enteringHCI = round1(m.origHCI + cutsPriorToTarget + adHocTarget);
      const roundAtWeek = m.weeklyRounds ? m.weeklyRounds.get(targetWeek) : null;
      const playingStrokes = isCurrentLatest
        ? calculatePlayingHandicap(activeHCI, state.course)
        : (roundAtWeek ? roundAtWeek.playingHcap : calculatePlayingHandicap(enteringHCI, state.course));

      return {
        memberId: m.memberId,
        name: m.name,
        surname: getSurname(m.name),
        inLeague: m.inLeague,
        currentHCI: activeHCI,
        playingStrokes: playingStrokes,
        roundsPlayed: 0,
        roundsAtBingo: null,
        bingoWeek: null,
        latestRound: null,
        completedHoles: new Map() // holeIdx -> { firstWeek, bestGross, nett, strokes, par, points, isGross2, isEagleOrBetter }
      };
    });

    let firstWinner = null;

    for (let w = 1; w <= targetWeek; w++) {
      playerTrackers.forEach(p => {
        const rawMember = state.processedMembers.get(p.memberId);
        const round = rawMember ? rawMember.weeklyRounds.get(w) : null;
        if (!round) return;

        p.roundsPlayed++;
        p.latestRound = round;

        const grossScores = round.grossScores || [];
        const holeStrokes = round.holeStrokes || [];
        const holePoints = round.holePoints || [];

        for (let h = 0; h < 18; h++) {
          const g = grossScores[h];
          const par = holes[h].par;
          const strokes = holeStrokes[h] !== undefined ? holeStrokes[h] : 0;
          const pts = holePoints[h] !== undefined ? holePoints[h] : 0;
          const nett = (g !== undefined && g !== null && g > 0) ? (g - strokes) : 99;

          let isHit = false;
          if (isNetBirdie) {
            // Net Birdie or better: nett score <= par - 1 (or Stableford points >= 3)
            isHit = (g > 0 && nett <= (par - 1));
          } else {
            // Gross Par or better: gross score <= par
            isHit = (g > 0 && g <= par);
          }

          if (isHit) {
            const isEagleOrBetter = isNetBirdie ? (nett <= par - 2) : (g <= par - 2);
            const isGrossBirdie = (g > 0 && g <= par - 1);
            if (!p.completedHoles.has(h)) {
              p.completedHoles.set(h, {
                firstWeek: w,
                bestGross: g,
                nett: nett,
                strokes: strokes,
                par: par,
                points: pts,
                isGross2: (g === 2),
                isGrossBirdie: isGrossBirdie,
                isUnderPar: isNetBirdie ? (nett < par) : (g < par),
                isEagleOrBetter: isEagleOrBetter
              });
            } else {
              const existing = p.completedHoles.get(h);
              const isBetter = isNetBirdie
                ? (nett < existing.nett || (nett === existing.nett && g < existing.bestGross))
                : (g < existing.bestGross);
              if (isBetter) {
                existing.bestGross = g;
                existing.nett = nett;
                existing.strokes = strokes;
                existing.points = pts;
                existing.isGross2 = (g === 2);
                existing.isGrossBirdie = isGrossBirdie;
                existing.isUnderPar = isNetBirdie ? (nett < par) : (g < par);
                existing.isEagleOrBetter = isEagleOrBetter;
              } else if (isGrossBirdie && !existing.isGrossBirdie) {
                existing.isGrossBirdie = true;
                if (g < existing.bestGross) {
                  existing.bestGross = g;
                }
                if (g === 2) {
                  existing.isGross2 = true;
                }
              }
            }
          }
        }

        // Check if player just achieved Bingo (18/18 holes completed)
        if (p.completedHoles.size === 18 && p.bingoWeek === null) {
          p.bingoWeek = w;
          p.roundsAtBingo = p.roundsPlayed;
          if (!firstWinner) {
            firstWinner = p;
          }
        }
      });
    }

    // Sort players:
    // 1. Bingo completed (bingoWeek !== null) sorted by bingoWeek ASC, then roundsAtBingo ASC, then surname ASC
    // 2. In progress sorted by completedHoles.size DESC, then roundsPlayed ASC (efficiency), then surname ASC
    playerTrackers.sort((a, b) => {
      const aWon = a.bingoWeek !== null;
      const bWon = b.bingoWeek !== null;

      if (aWon && !bWon) return -1;
      if (!aWon && bWon) return 1;

      if (aWon && bWon) {
        if (a.bingoWeek !== b.bingoWeek) return a.bingoWeek - b.bingoWeek;
        if (a.roundsAtBingo !== b.roundsAtBingo) return a.roundsAtBingo - b.roundsAtBingo;
        return a.surname.localeCompare(b.surname) || a.name.localeCompare(b.name);
      }

      if (b.completedHoles.size !== a.completedHoles.size) {
        return b.completedHoles.size - a.completedHoles.size;
      }

      if (a.roundsPlayed !== b.roundsPlayed) {
        if (a.roundsPlayed === 0) return 1;
        if (b.roundsPlayed === 0) return -1;
        return a.roundsPlayed - b.roundsPlayed;
      }

      return a.surname.localeCompare(b.surname) || a.name.localeCompare(b.name);
    });

    // Assign rank positions
    let i = 0;
    while (i < playerTrackers.length) {
      if (playerTrackers[i].roundsPlayed === 0) {
        playerTrackers[i].pos = '-';
        i++;
        continue;
      }

      let j = i + 1;
      while (
        j < playerTrackers.length &&
        playerTrackers[j].roundsPlayed > 0 &&
        playerTrackers[j].bingoWeek === playerTrackers[i].bingoWeek &&
        playerTrackers[j].completedHoles.size === playerTrackers[i].completedHoles.size &&
        playerTrackers[j].roundsPlayed === playerTrackers[i].roundsPlayed
      ) {
        j++;
      }
      const tiedGroupSize = j - i;
      const rankStr = tiedGroupSize > 1 ? `T${i + 1}` : `${i + 1}`;
      for (let k = i; k < j; k++) {
        playerTrackers[k].pos = rankStr;
      }
      i = j;
    }

    return {
      players: playerTrackers,
      winner: firstWinner,
      targetWeek: targetWeek,
      totalEntrants: entrants.length,
      mode: currentMode
    };
  }

  /**
   * Populate Bingo Week Selector
   */
  function populateParBingoWeekSelector() {
    if (!elements.parbingoWeekSelect) return;
    elements.parbingoWeekSelect.innerHTML = '';
    if (state.weeksData.length === 0) {
      const opt = document.createElement('option');
      opt.value = 0;
      opt.textContent = 'No weeks recorded';
      elements.parbingoWeekSelect.appendChild(opt);
      return;
    }

    const currentWeek = state.parbingoWeek || state.latestWeek;
    state.weeksData.forEach(w => {
      const opt = document.createElement('option');
      opt.value = w.weekNum;
      opt.textContent = `Week ${w.weekNum}`;
      if (w.weekNum === currentWeek) {
        opt.selected = true;
      }
      elements.parbingoWeekSelect.appendChild(opt);
    });

    updateParBingoNavButtons();
  }

  function updateParBingoNavButtons() {
    const currentWeek = state.parbingoWeek || state.latestWeek;
    if (elements.btnParbingoPrev) {
      elements.btnParbingoPrev.disabled = currentWeek <= 1;
    }
    if (elements.btnParbingoNext) {
      elements.btnParbingoNext.disabled = currentWeek >= state.latestWeek;
    }
  }

  /**
   * View: Bingo Renderer (Gross Pars & Net Birdies)
   */
  function renderParBingoView() {
    if (!elements.parbingoTbody) return;

    populateParBingoWeekSelector();

    const asOfWeek = state.parbingoWeek || state.latestWeek;
    const cfg = state.bingoConfig || DEFAULT_BINGO_CONFIG;

    const hideEligibility = (typeof cfg.hideEligibility === 'boolean')
      ? cfg.hideEligibility
      : (typeof cfg.showEligibility === 'boolean' ? !cfg.showEligibility : Boolean(cfg.hideEligibilityFilter || cfg.hideEligibilityDropdown));
    const elGroup = elements.parbingoEligibilityGroup || (elements.parbingoFilterEligibility ? elements.parbingoFilterEligibility.closest('.filter-group') : null);
    if (elGroup) {
      elGroup.style.display = hideEligibility ? 'none' : 'inline-flex';
      elGroup.classList.toggle('is-hidden', hideEligibility);
    }

    const defaultEligibility = (cfg.eligibility === 'all' || cfg.eligibility === 'open') ? 'all' : 'league';
    let eligibility = defaultEligibility;
    if (!hideEligibility && elements.parbingoFilterEligibility) {
      eligibility = elements.parbingoFilterEligibility.value || defaultEligibility;
    } else if (elements.parbingoFilterEligibility) {
      elements.parbingoFilterEligibility.value = defaultEligibility;
    }
    state.parbingoEligibility = eligibility;

    const currentMode = state.bingoMode || 'nett';
    const isNetBirdie = currentMode === 'nett';

    const hideMode = Boolean(cfg.hideModeOptions || cfg.hideModeToggle || cfg.hideWinnerOptions);
    if (elements.bingoModeToggleGroup) {
      elements.bingoModeToggleGroup.style.display = hideMode ? 'none' : 'inline-flex';
      elements.bingoModeToggleGroup.classList.toggle('is-hidden', hideMode);
    }

    // Synchronize mode buttons
    if (elements.btnBingoModeGross && elements.btnBingoModeNett) {
      if (isNetBirdie) {
        elements.btnBingoModeNett.classList.add('active');
        elements.btnBingoModeGross.classList.remove('active');
      } else {
        elements.btnBingoModeGross.classList.add('active');
        elements.btnBingoModeNett.classList.remove('active');
      }
    }

    const query = (elements.parbingoSearch ? elements.parbingoSearch.value : '').trim().toLowerCase();

    // Subtitle indicator
    if (elements.parbingoSubtitle) {
      const elLabel = eligibility === 'all' ? 'All Club Members (Open)' : 'Winter League Members Only';
      const targetLabel = isNetBirdie ? 'net birdie or better' : 'gross par or better';
      const formatLabel = isNetBirdie ? 'Net scores (after handicap strokes)' : 'Gross scores only';
      const resolved = getResolvedTabInfoText('tab-parbingo', { weekNum: asOfWeek });
      elements.parbingoSubtitle.innerHTML = formatInfoTextHtml(resolved);
    }

    const bingoData = calculateParBingo(asOfWeek, eligibility, currentMode);
    const holes = state.course ? state.course.holes : [];

    // Render Winner / Progress Banner
    if (elements.parbingoBanner) {
      const isWinner = Boolean(bingoData.winner);
      const isProgress = !isWinner;
      const hideBanner = Boolean(cfg.hideBanner);
      const hideProgressBanner = (cfg.hideProgressBanner !== false && cfg.hideInfoSection !== false);
      const shouldHide = hideBanner || (isProgress && hideProgressBanner);

      if (shouldHide) {
        elements.parbingoBanner.style.display = 'none';
        elements.parbingoBanner.innerHTML = '';
      } else {
        elements.parbingoBanner.style.display = '';
        const modeTitle = isNetBirdie ? 'Net Birdies Bingo' : 'Gross Pars Bingo';
        const modeTargetDesc = isNetBirdie ? 'net birdie or better' : 'gross par or better';
        if (bingoData.winner) {
          const w = bingoData.winner;
          elements.parbingoBanner.innerHTML = `
            <div class="parbingo-banner-winner">
              <div class="parbingo-banner-title">
                🏆 ${modeTitle} Champion Crowned in Week ${w.bingoWeek}!
              </div>
              <div class="parbingo-banner-subtitle">
                <strong>${escapeHtml(w.name)}</strong> is the first player to register a ${modeTargetDesc} on all 18 holes of the course!
              </div>
              <div class="parbingo-banner-stats">
                <span class="parbingo-stat-pill">Winner: <strong>${escapeHtml(w.name)}</strong></span>
                <span class="parbingo-stat-pill">Winning Round: <strong>Week ${w.bingoWeek}</strong></span>
                <span class="parbingo-stat-pill">Rounds Taken: <strong>${w.roundsAtBingo}</strong></span>
                <span class="parbingo-stat-pill">Holes: <strong>18 / 18 Completed 🎯</strong></span>
              </div>
            </div>
          `;
        } else {
          const topContender = bingoData.players.find(p => p.roundsPlayed > 0);
          const topCount = topContender ? topContender.completedHoles.size : 0;
          const leaderName = topContender ? topContender.name : 'None';
          const remHoles = 18 - topCount;
          const activeCount = bingoData.players.filter(p => p.roundsPlayed > 0).length;

          elements.parbingoBanner.innerHTML = `
            <div class="parbingo-banner-progress">
              <div class="parbingo-banner-title">
                🎱 ${modeTitle} in Progress (Through Round ${asOfWeek} of ${state.latestWeek})
              </div>
              <div class="parbingo-banner-subtitle">
                No player has completed all 18 holes yet. Current leader: <strong>${escapeHtml(leaderName)}</strong> with <strong>${topCount} / 18 holes</strong>!
              </div>
              <div class="parbingo-banner-stats">
                <span class="parbingo-stat-pill">Leader: <strong>${escapeHtml(leaderName)}</strong> (${topCount}/18)</span>
                <span class="parbingo-stat-pill">Needed to Win: <strong>${remHoles} hole${remHoles === 1 ? '' : 's'}</strong></span>
                <span class="parbingo-stat-pill">Active Players: <strong>${activeCount}</strong></span>
              </div>
            </div>
          `;
        }
      }
    }

    // Render Table Header with Hole info
    if (elements.parbingoTheadTr) {
      let holeHeadersHtml = '';
      holes.forEach(h => {
        holeHeadersHtml += `
          <th class="text-center hole-col" title="Hole ${h.hole} • Par ${h.par} • Stroke Index ${h.si}">
            ${h.hole}
          </th>
        `;
      });

      elements.parbingoTheadTr.innerHTML = `
        <th class="text-center pos-col" style="width: 50px;">Pos</th>
        <th class="sticky-col-name player-name-col" style="width: 24%; min-width: 170px;"><span class="th-full">Player Name</span><span class="th-short">Player</span></th>
        <th class="text-center bingo-status-col" style="width: 110px;">Status</th>
        <th class="text-center rounds-col" style="width: 65px;" title="Rounds played up to Week ${asOfWeek}"><span class="th-full">PLD</span><span class="th-short">PLD</span></th>
        ${holeHeadersHtml}
      `;
    }

    // Render Table Body
    elements.parbingoTbody.innerHTML = '';

    let displayList = bingoData.players;
    if (query) {
      displayList = displayList.filter(p => p.name.toLowerCase().includes(query));
    }

    if (displayList.length === 0) {
      elements.parbingoTbody.innerHTML = `
        <tr>
          <td colspan="22" class="empty-state">No matching players found.</td>
        </tr>
      `;
      return;
    }

    displayList.forEach(p => {
      const tr = document.createElement('tr');
      const hasRound = Boolean(p.latestRound);
      if (hasRound) {
        tr.className = 'clickable-row';
        tr.title = 'Click to view scorecard';
      }

      let rankClass = '';
      if (p.bingoWeek !== null) {
        if (p === bingoData.winner) {
          rankClass = 'rank-top-1';
        } else {
          rankClass = 'rank-top-2';
        }
      }

      // Status badge
      let statusHtml = '';
      if (p.bingoWeek !== null) {
        statusHtml = `<span class="badge-bingo-won" title="Completed all 18 holes in Week ${p.bingoWeek}!">🎉 Wk ${p.bingoWeek} BINGO</span>`;
      } else {
        statusHtml = `<span class="badge-bingo-count" title="${p.completedHoles.size} of 18 holes completed">${p.completedHoles.size} / 18</span>`;
      }

      // Hole cells
      let holeCellsHtml = '';
      for (let h = 0; h < 18; h++) {
        if (p.completedHoles.has(h)) {
          const entry = p.completedHoles.get(h);
          let chipClass = 'bingo-hit';

          if (isNetBirdie) {
            // Net Birdie display: show X, yellow if gross birdie
            if (entry.isGrossBirdie || entry.isGross2) {
              chipClass += ' gross-birdie';
            } else if (entry.isEagleOrBetter) {
              chipClass += ' under-par';
            }
            const grossDesc = entry.bestGross <= entry.par - 2
              ? `Gross Eagle (${entry.bestGross})`
              : (entry.bestGross === entry.par - 1 ? `Gross Birdie (${entry.bestGross})` : `Gross ${entry.bestGross}`);
            const tip = `Hole ${h + 1} (Par ${entry.par}, SI ${holes[h] ? holes[h].si : '-'}): Nett ${entry.nett} (${grossDesc} - ${entry.strokes} stks = ${entry.points} pts) in Wk ${entry.firstWeek}`;
            holeCellsHtml += `<td class="text-center hole-col" title="${escapeHtml(tip)}"><span class="${chipClass}">X</span></td>`;
          } else {
            // Gross Par display
            if (entry.isGrossBirdie || entry.isGross2) {
              chipClass += ' gross-birdie';
            } else if (entry.isUnderPar) {
              chipClass += ' under-par';
            }
            const tip = `Hole ${h + 1} (Par ${entry.par}): Gross ${entry.bestGross} in Wk ${entry.firstWeek}`;
            holeCellsHtml += `<td class="text-center hole-col" title="${escapeHtml(tip)}"><span class="${chipClass}">X</span></td>`;
          }
        } else {
          const par = holes[h] ? holes[h].par : 4;
          const si = holes[h] ? holes[h].si : '-';
          const tip = isNetBirdie
            ? `Hole ${h + 1} (Par ${par}, SI ${si}): Needs net birdie or better`
            : `Hole ${h + 1} (Par ${par}): Needs gross par (${par}) or better`;
          holeCellsHtml += `<td class="text-center hole-col" title="${escapeHtml(tip)}"></td>`;
        }
      }

      tr.innerHTML = `
        <td class="text-center pos-col"><span class="rank-badge ${rankClass}">${p.pos}</span></td>
        <td class="sticky-col-name player-name-cell">${escapeHtml(p.name)} <span class="player-hci">${formatPlayerHci(p.currentHCI, p.playingStrokes)}</span></td>
        <td class="text-center bingo-status-col">${statusHtml}</td>
        <td class="text-center font-bold rounds-col" style="color: var(--text-muted);">${p.roundsPlayed}</td>
        ${holeCellsHtml}
      `;

      if (p.roundsPlayed > 0 || hasRound) {
        tr.addEventListener('click', () => {
          toggleBingoAccordion(tr, p, holes, isNetBirdie);
        });
      }

      elements.parbingoTbody.appendChild(tr);
    });
  }

  /* ==========================================================================
   * Winter League Cup Engine & View Renderers (Concept Feature - Access via /cup)
   * ========================================================================== */

  /**
   * Helper: Berger Circle Round-Robin Generator for any number of players across rounds.
   * If a pot has an odd number of players, a ghost opponent 'Course (Par 36)'
   * is added so every member has a scheduled match each week without sitting out.
   * If maxWeeks > n - 1 (e.g. 10 weeks for 10 players), additional rounds repeat
   * fixtures with reversed home/away pairings.
   */
  const CUP_COURSE_MEMBER_ID = '__PAR_36__';

  function generateBergerSchedule(players, maxWeeks = 10) {
    let list = players.slice();
    const hasGhost = list.length % 2 !== 0;
    if (hasGhost) {
      list.push({
        memberId: CUP_COURSE_MEMBER_ID,
        name: 'Course (Par 36)',
        isGhost: true,
        origHCI: 0,
        seed: 'Par'
      });
    }
    const n = list.length;
    const fixturesByWeek = [];
    const rotating = list.slice(1);
    const totalRounds = Math.max(n - 1, maxWeeks);

    for (let r = 0; r < totalRounds; r++) {
      const weekMatches = [];
      const topRow = [list[0]].concat(rotating.slice(0, (n / 2) - 1));
      const bottomRow = rotating.slice((n / 2) - 1).reverse();
      const isReverseRound = r >= (n - 1);

      for (let i = 0; i < n / 2; i++) {
        let h = topRow[i];
        let a = bottomRow[i];

        if (isReverseRound) {
          const temp = h;
          h = a;
          a = temp;
        }

        if (h.isGhost && !a.isGhost) {
          weekMatches.push({ home: a, away: h });
        } else {
          weekMatches.push({ home: h, away: a });
        }
      }
      fixturesByWeek.push(weekMatches);

      // Rotate clockwise
      const last = rotating.pop();
      rotating.unshift(last);
    }
    return fixturesByWeek.slice(0, maxWeeks);
  }

  /**
   * Main Cup Competition Engine:
   * 1. Includes ALL Winter League members (sorted by origHCI ASC, name ASC) - no cuts or reserves.
   * 2. Partitions players into skill-balanced Pots (e.g. 5 pots of 10 players).
   * 3. Generates round-robin fixtures within pots across group weeks (e.g. 10 weeks).
   * 4. Ingests weekly Stableford points from state.weeklyResults to score matchplay.
   * 5. Tracks score differential to par (diff = points - 35 when >= 36) accumulated across weeks.
   * 6. Ranks ALL players in a single unified table (Points -> Diff -> PF -> Fewest Lost -> origHCI).
   * 7. Projects Top 16 knockout bracket (1v16, 8v9, 4v13, 5v12, 2v15, 7v10, 3v14, 6v11).
   */
  function calculateCupCompetition() {
    if (!state.members || state.members.length === 0) return;

    const cfg = state.cupConfig || DEFAULT_CUP_CONFIG;
    const startWeek = (typeof cfg.startWeek === 'number' && cfg.startWeek >= 1) ? cfg.startWeek : 1;
    const potsCount = cfg.potsCount || 5;
    const groupWeeks = cfg.groupWeeks || 10;

    // 1. Filter ALL Winter League members eligible for the Cup (inLeague && inCup !== false) and sort by origHCI ASC, name ASC
    const leagueMembers = state.members
      .filter(m => m.inLeague && m.inCup !== false)
      .slice()
      .sort((a, b) => a.origHCI - b.origHCI || a.name.localeCompare(b.name));

    const totalLeaguePlayers = leagueMembers.length;

    const POT_NAMES = [
      'Pot 1',
      'Pot 2',
      'Pot 3',
      'Pot 4',
      'Pot 5',
      'Pot 6'
    ].slice(0, potsCount);

    // 2. Partition all players into balanced pots
    // Base size and remainder distribution (remainder assigned from bottom pot up)
    const baseSize = Math.floor(totalLeaguePlayers / potsCount);
    const remainder = totalLeaguePlayers % potsCount;
    const rawPots = Array.from({ length: potsCount }, () => []);
    let cursor = 0;
    for (let p = 0; p < potsCount; p++) {
      const extra = (p >= (potsCount - remainder)) ? 1 : 0;
      const size = baseSize + extra;
      rawPots[p] = leagueMembers.slice(cursor, cursor + size);
      cursor += size;
    }

    const pots = [];
    const playerStatsMap = new Map();
    let overallSeedCursor = 1;

    for (let p = 0; p < potsCount; p++) {
      const potPlayers = rawPots[p].map((player, idx) => {
        const enriched = {
          ...player,
          pot: p + 1,
          potName: POT_NAMES[p],
          seed: idx + 1,
          overallSeed: overallSeedCursor++,
          played: 0,
          won: 0,
          drawn: 0,
          lost: 0,
          pointsFor: 0,
          pointsAgainst: 0,
          diff: 0,
          cupPoints: 0,
          matchHistory: [] // Array of { week, opponent, ownPts, oppPts, diff, outcome, cupPts }
        };
        playerStatsMap.set(String(player.memberId), enriched);
        return enriched;
      });
      pots.push(potPlayers);
    }

    // Register ghost Course (Par 36) in playerStatsMap for safe lookups
    playerStatsMap.set(CUP_COURSE_MEMBER_ID, {
      memberId: CUP_COURSE_MEMBER_ID,
      name: 'Course (Par 36)',
      isGhost: true,
      seed: 'Par',
      origHCI: 0,
      pot: 0
    });

    // 3. Generate round-robin fixtures for each pot (groupWeeks rounds)
    const potFixtures = pots.map(pot => generateBergerSchedule(pot, groupWeeks));

    // 4. Map weekly Stableford points for each player across played weeks
    const weeklyPointsMap = new Map();
    const availableWeeks = state.latestWeek || 0;

    for (let w = 1; w <= availableWeeks; w++) {
      const weekRoundResults = state.weeklyResults.get(w) || [];
      weekRoundResults.forEach(r => {
        const pts = (typeof r.totalWithBonus === 'number')
          ? r.totalWithBonus
          : ((typeof r.stablefordTotal === 'number')
            ? r.stablefordTotal
            : ((typeof r.points === 'number') ? r.points : 0));
        weeklyPointsMap.set(`${w}_${String(r.memberId)}`, pts);
      });
    }

    // 5. Evaluate matches for rounds 1 to groupWeeks (mapped to season weeks startWeek to startWeek + groupWeeks - 1)
    const weeksFixtures = [];

    for (let r = 1; r <= groupWeeks; r++) {
      const seasonWeek = startWeek + (r - 1);
      const weekMatches = [];
      const hasScoresThisWeek = seasonWeek <= availableWeeks;

      for (let p = 0; p < potsCount; p++) {
        const roundMatches = potFixtures[p][r - 1] || [];
        roundMatches.forEach(rm => {
          const p1 = playerStatsMap.get(String(rm.home.memberId));
          const p2 = playerStatsMap.get(String(rm.away.memberId));

          const key1 = `${seasonWeek}_${p1.memberId}`;
          const isCourseMatch = p2.isGhost;
          const key2 = isCourseMatch ? null : `${seasonWeek}_${p2.memberId}`;

          const p1Played = weeklyPointsMap.has(key1);
          const p2Played = isCourseMatch ? false : weeklyPointsMap.has(key2);

          const p1Pts = (p1Played && typeof weeklyPointsMap.get(key1) === 'number') ? weeklyPointsMap.get(key1) : 0;
          const p2Pts = isCourseMatch ? 36 : ((p2Played && typeof weeklyPointsMap.get(key2) === 'number') ? weeklyPointsMap.get(key2) : 0);

          let status = 'scheduled';
          let outcome = 'Scheduled';
          let winnerId = null;
          let p1CupPts = 0;
          let p2CupPts = 0;

          if (isCourseMatch) {
            // Player vs Course (Par 36)
            if (hasScoresThisWeek) {
              status = 'completed';
              p1.played += 1;
              p1.pointsFor += p1Pts;
              p1.pointsAgainst += 36;

              // Diff bonus: Only changes if a player gets 36 points or more (diff = pts - 35).
              // 36 points gives +1, 37 gives +2, 38 gives +3, etc.
              // If player does not get over 35 points (pts <= 35) or DNP, diff does not change (0).
              const p1DiffToPar = (p1Played && p1Pts >= 36) ? (p1Pts - 35) : 0;
              if (p1Played && p1Pts >= 36) {
                p1.diff += p1DiffToPar;
              }

              if (p1Played) {
                if (p1Pts > 36) {
                  outcome = `${p1.name} Win (Beat Par)`;
                  winnerId = p1.memberId;
                  p1CupPts = 3;
                  p1.won += 1;
                } else if (p1Pts === 36) {
                  outcome = 'Draw vs Par';
                  winnerId = null;
                  p1CupPts = 1;
                  p1.drawn += 1;
                } else {
                  outcome = 'Course Win (Under Par)';
                  winnerId = CUP_COURSE_MEMBER_ID;
                  p1CupPts = 0;
                  p1.lost += 1;
                }
              } else {
                outcome = 'Course Win (DNP)';
                winnerId = CUP_COURSE_MEMBER_ID;
                p1CupPts = 0;
                p1.lost += 1;
              }

              p1.cupPoints += p1CupPts;

              p1.matchHistory.push({
                round: r,
                week: seasonWeek,
                opponent: p2,
                ownPts: p1Pts,
                oppPts: 36,
                hasPlayed: p1Played,
                diff: p1DiffToPar,
                outcome: p1CupPts === 3 ? 'Win' : (p1CupPts === 1 ? 'Draw' : 'Loss'),
                cupPts: p1CupPts
              });
            }
          } else {
            // Player vs Player
            if (hasScoresThisWeek) {
              status = 'completed';
              p1.played += 1;
              p2.played += 1;
              p1.pointsFor += p1Pts;
              p1.pointsAgainst += p2Pts;
              p2.pointsFor += p2Pts;
              p2.pointsAgainst += p1Pts;

              // Diff bonus: Only changes if a player gets 36 points or more (diff = pts - 35).
              // 36 points gives +1, 37 gives +2, 38 gives +3, etc.
              // If player does not get over 35 points (pts <= 35) or DNP, diff does not change (0).
              const p1DiffToPar = (p1Played && p1Pts >= 36) ? (p1Pts - 35) : 0;
              const p2DiffToPar = (p2Played && p2Pts >= 36) ? (p2Pts - 35) : 0;

              if (p1Played && p1Pts >= 36) {
                p1.diff += p1DiffToPar;
              }
              if (p2Played && p2Pts >= 36) {
                p2.diff += p2DiffToPar;
              }

              if (p1Played && p2Played) {
                if (p1Pts > p2Pts) {
                  outcome = `${p1.name} Win`;
                  winnerId = p1.memberId;
                  p1CupPts = 3;
                  p1.won += 1;
                  p2.lost += 1;
                } else if (p2Pts > p1Pts) {
                  outcome = `${p2.name} Win`;
                  winnerId = p2.memberId;
                  p2CupPts = 3;
                  p2.won += 1;
                  p1.lost += 1;
                } else {
                  outcome = 'Draw';
                  p1CupPts = 1;
                  p2CupPts = 1;
                  p1.drawn += 1;
                  p2.drawn += 1;
                }
              } else if (p1Played && !p2Played) {
                // p1 played, p2 DNP -> p1 Win (3 pts), p2 Loss (0 pts)
                outcome = `${p1.name} Win`;
                winnerId = p1.memberId;
                p1CupPts = 3;
                p1.won += 1;
                p2.lost += 1;
              } else if (!p1Played && p2Played) {
                // p2 played, p1 DNP -> p2 Win (3 pts), p1 Loss (0 pts)
                outcome = `${p2.name} Win`;
                winnerId = p2.memberId;
                p2CupPts = 3;
                p2.won += 1;
                p1.lost += 1;
              } else {
                // Neither player played (0 - 0): neither gets points, both register a loss, fixture counts as played
                outcome = 'Uncontested (Loss for both)';
                winnerId = null;
                p1CupPts = 0;
                p2CupPts = 0;
                p1.lost += 1;
                p2.lost += 1;
              }

              p1.cupPoints += p1CupPts;
              p2.cupPoints += p2CupPts;

              p1.matchHistory.push({
                round: r,
                week: seasonWeek,
                opponent: p2,
                ownPts: p1Pts,
                oppPts: p2Pts,
                hasPlayed: p1Played,
                diff: p1DiffToPar,
                outcome: p1CupPts === 3 ? 'Win' : (p1CupPts === 1 ? 'Draw' : 'Loss'),
                cupPts: p1CupPts
              });

              p2.matchHistory.push({
                round: r,
                week: seasonWeek,
                opponent: p1,
                ownPts: p2Pts,
                oppPts: p1Pts,
                hasPlayed: p2Played,
                diff: p2DiffToPar,
                outcome: p2CupPts === 3 ? 'Win' : (p2CupPts === 1 ? 'Draw' : 'Loss'),
                cupPts: p2CupPts
              });
            }
          }

          weekMatches.push({
            pot: p + 1,
            potName: POT_NAMES[p],
            round: r,
            week: seasonWeek,
            player1: p1,
            score1: p1Pts,
            player2: p2,
            score2: isCourseMatch ? 36 : p2Pts,
            status,
            outcome,
            winnerId,
            diff1: (p1Played && p1Pts >= 36) ? (p1Pts - 35) : 0,
            diff2: isCourseMatch ? 0 : ((p2Played && p2Pts >= 36) ? (p2Pts - 35) : 0)
          });
        });
      }
      weeksFixtures.push(weekMatches);
    }

    // 6. Rank unified league standings (all league members):
    // 1. cupPoints DESC
    // 2. diff DESC (diff to par 36)
    // 3. pointsFor DESC
    // 4. Fewest matches lost ASC
    // 5. origHCI ASC
    const realPlayers = Array.from(playerStatsMap.values()).filter(p => !p.isGhost);
    const unifiedStandings = realPlayers.sort((a, b) => {
      if (b.cupPoints !== a.cupPoints) return b.cupPoints - a.cupPoints;
      if (b.diff !== a.diff) return b.diff - a.diff;
      if (b.pointsFor !== a.pointsFor) return b.pointsFor - a.pointsFor;
      if (a.lost !== b.lost) return a.lost - b.lost;
      return a.origHCI - b.origHCI;
    });

    unifiedStandings.forEach((p, idx) => {
      p.pos = idx + 1;
      p.isQualifying = idx < 16;
    });

    // 7. Knockout Bracket Top 16:
    const top16 = unifiedStandings.slice(0, 16);
    const r16Pairs = [
      { matchId: 1, seedA: 1, seedB: 16 },
      { matchId: 2, seedA: 8, seedB: 9 },
      { matchId: 3, seedA: 4, seedB: 13 },
      { matchId: 4, seedA: 5, seedB: 12 },
      { matchId: 5, seedA: 2, seedB: 15 },
      { matchId: 6, seedA: 7, seedB: 10 },
      { matchId: 7, seedA: 3, seedB: 14 },
      { matchId: 8, seedA: 6, seedB: 11 }
    ].map(m => ({
      ...m,
      playerA: top16[m.seedA - 1],
      playerB: top16[m.seedB - 1]
    }));

    state.cupData = {
      pots,
      potNames: POT_NAMES,
      weeksFixtures,
      unifiedStandings,
      top16,
      r16Pairs
    };
  }

  /**
   * Populates the week selector for Cup fixtures (Weeks startWeek to startWeek + groupWeeks - 1)
   */
  function populateCupWeekSelector() {
    const selects = [elements.cupWeekSelect, elements.cupDesktopWeekSelect].filter(Boolean);
    if (selects.length === 0) return;

    const cfg = state.cupConfig || DEFAULT_CUP_CONFIG;
    const startWeek = (typeof cfg.startWeek === 'number' && cfg.startWeek >= 1) ? cfg.startWeek : 1;
    const groupWeeks = cfg.groupWeeks || 10;
    const endWeek = startWeek + groupWeeks - 1;

    if (!state.cupWeek || state.cupWeek < startWeek || state.cupWeek > endWeek) {
      state.cupWeek = startWeek;
    }

    selects.forEach(sel => {
      sel.innerHTML = '';
      for (let w = startWeek; w <= endWeek; w++) {
        const roundNum = w - startWeek + 1;
        const opt = document.createElement('option');
        opt.value = w;
        opt.textContent = `Round ${roundNum} (Week ${w})`;
        if (w === state.cupWeek) {
          opt.selected = true;
        }
        sel.appendChild(opt);
      }
    });
  }

  /**
   * Main Cup View Switcher
   */
  function renderCupView() {
    if (!state.cupData) {
      calculateCupCompetition();
    }
    if (!state.cupData) return;

    // Desktop embeds fixtures next to the standings table, so redirect 'fixtures' subview to 'table' on desktop
    if (window.innerWidth > 768 && state.cupSubView === 'fixtures') {
      state.cupSubView = 'table';
    }

    // Apply header subtitle
    if (elements.cupSubtitle) {
      elements.cupSubtitle.innerHTML = formatInfoTextHtml(getResolvedTabInfoText('tab-cup'));
    }

    // Toggle subview navigation buttons
    if (elements.btnCupModeTable) elements.btnCupModeTable.classList.toggle('active', state.cupSubView === 'table');
    if (elements.btnCupModeFixtures) elements.btnCupModeFixtures.classList.toggle('active', state.cupSubView === 'fixtures');
    if (elements.btnCupModePots) elements.btnCupModePots.classList.toggle('active', state.cupSubView === 'pots');
    if (elements.btnCupModeBracket) elements.btnCupModeBracket.classList.toggle('active', state.cupSubView === 'bracket');

    // Show/hide subviews
    if (elements.cupViewTable) elements.cupViewTable.style.display = state.cupSubView === 'table' ? 'block' : 'none';
    if (elements.cupViewFixtures) elements.cupViewFixtures.style.display = state.cupSubView === 'fixtures' ? 'block' : 'none';
    if (elements.cupViewPots) elements.cupViewPots.style.display = state.cupSubView === 'pots' ? 'block' : 'none';
    if (elements.cupViewBracket) elements.cupViewBracket.style.display = state.cupSubView === 'bracket' ? 'block' : 'none';
    if (elements.cupDesktopFixturesNav) {
      const isMobile = window.innerWidth <= 768;
      elements.cupDesktopFixturesNav.style.display = (isMobile ? state.cupSubView !== 'bracket' : state.cupSubView === 'table') ? '' : 'none';
    }

    // Populate week selector if needed
    populateCupWeekSelector();

    // Render active subview
    switch (state.cupSubView) {
      case 'table':
        renderCupStandings();
        renderCupFixtures();
        break;
      case 'fixtures':
        renderCupFixtures();
        break;
      case 'pots':
        renderCupPots();
        break;
      case 'bracket':
        renderCupBracket();
        break;
    }
  }

  /**
   * Renders Unified 48-Player Standings Table
   */
  function renderCupStandings() {
    if (!elements.cupStandingsTbody || !state.cupData) return;
    elements.cupStandingsTbody.innerHTML = '';

    const query = (elements.cupSearch && elements.cupSearch.value.trim().toLowerCase()) || '';
    const standings = state.cupData.unifiedStandings;

    const filtered = query
      ? standings.filter(p => p.name.toLowerCase().includes(query))
      : standings;

    if (filtered.length === 0) {
      elements.cupStandingsTbody.innerHTML = `
        <tr><td colspan="9" class="empty-cell">No players match "${escapeHtml(query)}"</td></tr>
      `;
      return;
    }

    filtered.forEach(p => {
      const tr = document.createElement('tr');
      tr.className = `clickable-row ${p.isQualifying ? 'cup-top16-row' : ''}`;
      tr.title = 'Click to inspect player fixture schedule and match results';

      const diffClass = p.diff > 0 ? 'cup-diff-pos' : (p.diff < 0 ? 'cup-diff-neg' : 'cup-diff-zero');
      const diffFormatted = p.diff > 0 ? `+${p.diff}` : `${p.diff}`;

      const currentHci = getPlayerCurrentHci(p.memberId);
      const playingStrokes = calculatePlayingHandicap(currentHci, state.course);
      const hciHtml = `<span class="player-hci">${formatPlayerHci(currentHci, playingStrokes)}</span>`;

      tr.innerHTML = `
        <td class="text-center font-bold pos-col">${p.pos}</td>
        <td class="sticky-col-name player-name-cell">
          ${escapeHtml(p.name)}
          ${hciHtml}
        </td>
        <td class="text-center cup-pot-col"><span class="badge cup-pot-badge cup-pot-${p.pot}">Pot ${p.pot} (S${p.seed})</span></td>
        <td class="text-center font-bold cup-pld-col" style="color:var(--text-muted);">${p.played}</td>
        <td class="text-center font-bold cup-record-col" style="color:#15803d;">${p.won}</td>
        <td class="text-center cup-record-col" style="color:var(--text-muted);">${p.drawn}</td>
        <td class="text-center cup-record-col" style="color:#b91c1c;">${p.lost}</td>
        <td class="text-center font-bold cup-diff-col ${diffClass}">${diffFormatted}</td>
        <td class="text-center font-bold cup-pts-col" style="font-size:0.95rem; color:var(--primary);">${p.cupPoints}</td>
      `;

      tr.addEventListener('click', () => {
        toggleCupPlayerAccordion(tr, p);
      });

      elements.cupStandingsTbody.appendChild(tr);

      // Add visual demarcation line right after 16th position when not searching
      if (p.pos === 16 && !query) {
        const ko = (state.cupConfig && state.cupConfig.knockout) || {};
        const r16Week = ko.roundOf16Week || ko.r16Week || (state.cupConfig && state.cupConfig.knockoutWeeks && state.cupConfig.knockoutWeeks.r16Week) || 12;
        const cutlineTr = document.createElement('tr');
        cutlineTr.className = 'cup-cutline-row';
        cutlineTr.innerHTML = `
          <td colspan="9">
            🏆 TOP 16 QUALIFICATION CUTLINE — ADVANCE TO WEEK ${r16Week} KNOCKOUT
          </td>
        `;
        elements.cupStandingsTbody.appendChild(cutlineTr);
      }
    });
  }

  /**
   * Accordion detail row for Cup player match history
   */
  function toggleCupPlayerAccordion(tr, player) {
    const isAlreadyOpen = tr.classList.contains('accordion-open');
    closeAllAccordions();
    if (isAlreadyOpen) return;

    tr.classList.add('accordion-open');
    const detailTr = document.createElement('tr');
    detailTr.className = 'accordion-detail-row';

    let historyRowsHtml = '';
    const matches = player.matchHistory || [];

    if (matches.length === 0) {
      const cfg = state.cupConfig || DEFAULT_CUP_CONFIG;
      const startWeek = (typeof cfg.startWeek === 'number' && cfg.startWeek >= 1) ? cfg.startWeek : 1;
      historyRowsHtml = `<tr><td colspan="6" class="text-center" style="padding:0.75rem; color:var(--text-muted);">No completed matches yet. Scheduled matches begin in Week ${startWeek}.</td></tr>`;
    } else {
      matches.forEach(m => {
        const resColor = m.outcome === 'Win' ? '#15803d' : (m.outcome === 'Draw' ? '#b45309' : '#b91c1c');
        const diffText = m.hasPlayed ? (m.diff > 0 ? `+${m.diff}` : `${m.diff}`) : '-';
        const diffColor = m.hasPlayed ? (m.diff > 0 ? '#15803d' : (m.diff < 0 ? '#b91c1c' : 'var(--text-muted)')) : 'var(--text-muted)';
        const oppHciAtWeek = getPlayerEnteringHciAtWeek(m.opponent.memberId, m.week);
        const oppStrokesAtWeek = calculatePlayingHandicap(oppHciAtWeek, state.course);

        historyRowsHtml += `
          <tr style="border-bottom:1px solid rgba(0,0,0,0.05);">
            <td class="text-center font-bold" style="padding:0.4rem 0.5rem;">Week ${m.week}</td>
            <td style="padding:0.4rem 0.5rem;">vs ${escapeHtml(m.opponent.name)} <span class="player-hci">${formatPlayerHci(oppHciAtWeek, oppStrokesAtWeek)}</span> (Pot ${m.opponent.pot} - S${m.opponent.seed})</td>
            <td class="text-center font-bold" style="padding:0.4rem 0.5rem;">${m.ownPts} - ${m.oppPts} pts</td>
            <td class="text-center font-bold" style="padding:0.4rem 0.5rem; color:${resColor};">${m.outcome}</td>
            <td class="text-center font-bold" style="padding:0.4rem 0.5rem; color:${diffColor};">${diffText}</td>
            <td class="text-center font-bold" style="padding:0.4rem 0.5rem; color:var(--primary);">${m.cupPts} pts</td>
          </tr>
        `;
      });
    }

    const playerCurrentHci = getPlayerCurrentHci(player.memberId);
    const playerStrokes = calculatePlayingHandicap(playerCurrentHci, state.course);

    detailTr.innerHTML = `
      <td colspan="9" style="background:#f8fafc; padding:0.85rem 1.25rem;">
        <div style="margin-bottom:0.5rem; display:flex; justify-content:space-between; align-items:center;">
          <h4 style="margin:0; font-size:0.88rem; font-weight:800; color:var(--text-main);">
            Match Record: ${escapeHtml(player.name)} <span class="player-hci">${formatPlayerHci(playerCurrentHci, playerStrokes)}</span> — Pot ${player.pot} (Seed ${player.seed})
          </h4>
          <span style="font-size:0.75rem; color:var(--text-muted);">
            Record: ${player.won}W - ${player.drawn}D - ${player.lost}L | Diff to Par: ${player.diff >= 0 ? '+' : ''}${player.diff}
          </span>
        </div>
        <div style="background:#ffffff; border:1px solid var(--border); border-radius:var(--radius-sm); overflow:hidden;">
          <table style="width:100%; border-collapse:collapse; font-size:0.8rem;">
            <thead>
              <tr style="background:var(--surface-alt); border-bottom:1px solid var(--border); color:var(--text-muted);">
                <th class="text-center" style="padding:0.4rem 0.5rem;">Round</th>
                <th style="padding:0.4rem 0.5rem;">Opponent</th>
                <th class="text-center" style="padding:0.4rem 0.5rem;">Score</th>
                <th class="text-center" style="padding:0.4rem 0.5rem;">Outcome</th>
                <th class="text-center" style="padding:0.4rem 0.5rem;">Diff (Par 36)</th>
                <th class="text-center" style="padding:0.4rem 0.5rem;">Cup Pts</th>
              </tr>
            </thead>
            <tbody>
              ${historyRowsHtml}
            </tbody>
          </table>
        </div>
      </td>
    `;

    tr.parentNode.insertBefore(detailTr, tr.nextSibling);
  }

  /**
   * Renders Weekly Fixtures and Match Results
   */
  function renderCupFixtures() {
    const containers = [elements.cupFixturesContainer, elements.cupDesktopFixturesContainer].filter(Boolean);
    if (containers.length === 0 || !state.cupData) return;
    containers.forEach(c => { c.innerHTML = ''; });

    const cfg = state.cupConfig || DEFAULT_CUP_CONFIG;
    const startWeek = (typeof cfg.startWeek === 'number' && cfg.startWeek >= 1) ? cfg.startWeek : 1;
    const groupWeeks = cfg.groupWeeks || 10;
    const endWeek = startWeek + groupWeeks - 1;

    let weekNum = state.cupWeek;
    if (!weekNum || weekNum < startWeek || weekNum > endWeek) {
      weekNum = startWeek;
      state.cupWeek = weekNum;
    }

    if (elements.btnCupPrev) elements.btnCupPrev.disabled = state.cupWeek <= startWeek;
    if (elements.btnCupNext) elements.btnCupNext.disabled = state.cupWeek >= endWeek;
    if (elements.btnCupDesktopPrev) elements.btnCupDesktopPrev.disabled = state.cupWeek <= startWeek;
    if (elements.btnCupDesktopNext) elements.btnCupDesktopNext.disabled = state.cupWeek >= endWeek;
    if (elements.cupWeekSelect && elements.cupWeekSelect.value !== String(state.cupWeek)) {
      elements.cupWeekSelect.value = state.cupWeek;
    }
    if (elements.cupDesktopWeekSelect && elements.cupDesktopWeekSelect.value !== String(state.cupWeek)) {
      elements.cupDesktopWeekSelect.value = state.cupWeek;
    }

    const weekMatches = (state.cupData.weeksFixtures && state.cupData.weeksFixtures.find(wf => wf.length > 0 && wf[0].week === weekNum)) || [];
    const potFilter = 'all';
    const query = (elements.cupSearch && elements.cupSearch.value.trim().toLowerCase()) || '';

    let displayedMatches = weekMatches;
    if (potFilter !== 'all') {
      const potId = parseInt(potFilter, 10);
      displayedMatches = displayedMatches.filter(m => m.pot === potId);
    }
    if (query) {
      displayedMatches = displayedMatches.filter(m =>
        m.player1.name.toLowerCase().includes(query) || m.player2.name.toLowerCase().includes(query)
      );
    }

    if (displayedMatches.length === 0) {
      containers.forEach(c => {
        c.innerHTML = `
          <div class="empty-state" style="padding:2rem; text-align:center;">
            <p>No fixtures match your selected filter.</p>
          </div>
        `;
      });
      return;
    }

    // Group matches by Pot
    const potsGrouped = new Map();
    displayedMatches.forEach(m => {
      if (!potsGrouped.has(m.pot)) {
        potsGrouped.set(m.pot, []);
      }
      potsGrouped.get(m.pot).push(m);
    });

    // Render pot blocks in a 2-column grid: Championship next to Div 1, Div 2 next to Div 3
    const gridWrapper = document.createElement('div');
    gridWrapper.className = 'cup-fixtures-grid';

    // Order pots dynamically
    const potOrder = Array.from({ length: state.cupData.pots.length }, (_, i) => i + 1);
    potOrder.forEach(potId => {
      const matches = potsGrouped.get(potId);
      if (!matches || matches.length === 0) return;

      const potName = state.cupData.potNames[potId - 1] || `Pot ${potId}`;
      const block = document.createElement('div');
      block.className = `cup-fixtures-pot-block cup-pot-theme-${potId}`;

      let matchesHtml = '';
      matches.forEach(m => {
        const isCompleted = m.status === 'completed';
        const p1Won = isCompleted && m.winnerId === m.player1.memberId;
        const p2Won = isCompleted && m.winnerId === m.player2.memberId;
        const p1Lost = isCompleted && m.winnerId !== null && m.winnerId === m.player2.memberId;
        const p2Lost = isCompleted && m.winnerId !== null && m.winnerId === m.player1.memberId;
        const isDraw = isCompleted && m.winnerId === null && (m.score1 > 0 || m.score2 > 0);
        const bothDNP = isCompleted && m.score1 === 0 && m.score2 === 0;

        const scoreText = isCompleted ? `${m.score1} - ${m.score2}` : 'vs';

        const p1EnteringHci = getPlayerEnteringHciAtWeek(m.player1.memberId, weekNum);
        const p2EnteringHci = getPlayerEnteringHciAtWeek(m.player2.memberId, weekNum);
        const p1Strokes = calculatePlayingHandicap(p1EnteringHci, state.course);
        const p2Strokes = calculatePlayingHandicap(p2EnteringHci, state.course);

        const p1HciHtml = `<span class="player-hci">${formatPlayerHci(p1EnteringHci, p1Strokes)}</span>`;
        const p2HciHtml = `<span class="player-hci">${formatPlayerHci(p2EnteringHci, p2Strokes)}</span>`;

        const p1NameHtml = `<span class="cup-player-title">${escapeHtml(m.player1.name)}</span>`;
        const p2NameHtml = `<span class="cup-player-title">${escapeHtml(m.player2.name)}</span>`;

        matchesHtml += `
          <div class="cup-match-row ${isCompleted ? 'is-completed' : ''} ${bothDNP ? 'both-dnp' : ''}">
            <div class="cup-team-col team-home ${p1Won ? 'winner' : ''} ${p1Lost ? 'loser' : ''}">
              <span class="cup-team-info">
                ${p1NameHtml}
                <span class="cup-team-sub">${p1HciHtml}</span>
              </span>
            </div>

            <div class="cup-score-col">
              <span class="cup-score-badge ${isCompleted ? 'score-final' : 'score-vs'}">${scoreText}</span>
            </div>

            <div class="cup-team-col team-away ${p2Won ? 'winner' : ''} ${p2Lost ? 'loser' : ''}">
              <span class="cup-team-info">
                ${p2NameHtml}
                <span class="cup-team-sub">${p2HciHtml}</span>
              </span>
            </div>
          </div>
        `;
      });

      block.innerHTML = `
        <div class="cup-fixtures-pot-header">
          <span>${escapeHtml(potName)}</span>
          <span style="font-size:0.75rem; font-weight:600; color:var(--text-muted);">${matches.length} Matches</span>
        </div>
        <div class="cup-matches-list">
          ${matchesHtml}
        </div>
      `;

      gridWrapper.appendChild(block);
    });

    containers.forEach((c, idx) => {
      c.appendChild(idx === 0 ? gridWrapper : gridWrapper.cloneNode(true));
    });
  }

  /**
   * Renders Pots and Seedings Breakdown
   */
  function renderCupPots() {
    if (!elements.cupPotsContainer || !state.cupData) return;
    elements.cupPotsContainer.innerHTML = '';

    const pots = state.cupData.pots || [];
    const potNames = state.cupData.potNames || [];

    pots.forEach((pot, pIdx) => {
      const potCard = document.createElement('div');
      potCard.className = `cup-pot-card cup-pot-theme-${pIdx + 1}`;

      const minHci = Math.min(...pot.map(p => p.origHCI)).toFixed(1);
      const maxHci = Math.max(...pot.map(p => p.origHCI)).toFixed(1);

      let itemsHtml = '';
      pot.forEach(p => {
        const currentHci = getPlayerCurrentHci(p.memberId);
        const strokes = calculatePlayingHandicap(currentHci, state.course);
        const hciHtml = `<span class="player-hci">${formatPlayerHci(currentHci, strokes)}</span>`;

        itemsHtml += `
          <li class="cup-pot-item">
            <div class="cup-pot-player" title="${escapeHtml(p.name)}">
              <span class="cup-seed-badge">S${p.seed}</span>
              <span class="player-name">${escapeHtml(p.name)}</span>
            </div>
            ${hciHtml}
          </li>
        `;
      });

      potCard.innerHTML = `
        <div class="cup-pot-header">
          <h3 class="cup-pot-title">${escapeHtml(potNames[pIdx])}</h3>
          <p class="cup-pot-subtitle">HCI Range: ${minHci} – ${maxHci} | ${pot.length} Players</p>
        </div>
        <ul class="cup-pot-list">
          ${itemsHtml}
        </ul>
      `;

      elements.cupPotsContainer.appendChild(potCard);
    });

    // Add Course / Par 36 Notice Card if any pot has an odd player count
    const hasOddPot = pots.some(pot => pot.length % 2 !== 0);
    if (hasOddPot) {
      const parCard = document.createElement('div');
      parCard.className = 'cup-reserve-box';
      parCard.innerHTML = `
        <div>
          <span class="badge" style="background:#e0e7ff; color:#3730a3; font-weight:800; margin-right:8px;">Par Opponent</span>
          <strong>Course (Par 36)</strong> — Odd-sized pots feature 1 match against Par per week
        </div>
        <div style="font-size:0.75rem; color:var(--text-muted);">
          Beat Par (&gt;36 pts): Win (3 pts) • Equal Par (36 pts): Draw (1 pt) • Under Par (&lt;36 pts / DNP): Loss (0 pts)
        </div>
      `;
      elements.cupPotsContainer.appendChild(parCard);
    }
  }

  const CUP_BRACKET_ROUNDS = ['r16', 'qf', 'sf', 'final'];

  function setCupBracketRound(roundVal) {
    if (!CUP_BRACKET_ROUNDS.includes(roundVal)) roundVal = 'r16';
    state.cupBracketRound = roundVal;
    if (elements.cupBracketRoundSelect) {
      elements.cupBracketRoundSelect.value = roundVal;
    }
    const board = elements.cupBracketContainer ? elements.cupBracketContainer.querySelector('.cup-bracket-board') : null;
    if (board) {
      board.setAttribute('data-active-round', roundVal);
    }
  }

  function cycleCupBracketRound(direction) {
    const current = state.cupBracketRound || 'r16';
    let idx = CUP_BRACKET_ROUNDS.indexOf(current);
    if (idx === -1) idx = 0;
    let nextIdx = idx + direction;
    if (nextIdx < 0) nextIdx = CUP_BRACKET_ROUNDS.length - 1;
    if (nextIdx >= CUP_BRACKET_ROUNDS.length) nextIdx = 0;
    setCupBracketRound(CUP_BRACKET_ROUNDS[nextIdx]);
  }

  /**
   * Renders Projected Top 16 Knockout Tournament Bracket
   */
  function renderCupBracket() {
    if (!elements.cupBracketContainer || !state.cupData) return;
    elements.cupBracketContainer.innerHTML = '';

    const activeRound = state.cupBracketRound || 'r16';
    if (elements.cupBracketRoundSelect) {
      elements.cupBracketRoundSelect.value = activeRound;
    }

    const r16Pairs = state.cupData.r16Pairs || [];

    let r16TilesHtml = '';
    r16Pairs.forEach(m => {
      const a = m.playerA;
      const b = m.playerB;
      const aCurrentHci = getPlayerCurrentHci(a.memberId);
      const bCurrentHci = getPlayerCurrentHci(b.memberId);
      const aStrokes = calculatePlayingHandicap(aCurrentHci, state.course);
      const bStrokes = calculatePlayingHandicap(bCurrentHci, state.course);

      r16TilesHtml += `
        <div class="cup-bracket-tile">
          <div style="font-size:0.68rem; font-weight:700; color:var(--text-muted); margin-bottom:4px;">Match ${m.matchId}</div>
          <div class="cup-bracket-player">
            <span><strong>#${m.seedA}</strong> ${escapeHtml(a.name)} <span class="player-hci">(${aStrokes})</span></span>
            <span class="font-bold" style="color:var(--primary); font-size:0.75rem;">${a.cupPoints}pts</span>
          </div>
          <div class="cup-bracket-player">
            <span><strong>#${m.seedB}</strong> ${escapeHtml(b.name)} <span class="player-hci">(${bStrokes})</span></span>
            <span class="font-bold" style="color:var(--primary); font-size:0.75rem;">${b.cupPoints}pts</span>
          </div>
        </div>
      `;
    });

    const ko = (state.cupConfig && state.cupConfig.knockout) || {};
    const koWeeks = {
      r16Week: ko.roundOf16Week || ko.r16Week || (state.cupConfig && state.cupConfig.knockoutWeeks && state.cupConfig.knockoutWeeks.r16Week) || 12,
      qfWeek: ko.quarterFinalsWeek || ko.qfWeek || (state.cupConfig && state.cupConfig.knockoutWeeks && state.cupConfig.knockoutWeeks.qfWeek) || 13,
      sfWeek: ko.semiFinalsWeek || ko.sfWeek || (state.cupConfig && state.cupConfig.knockoutWeeks && state.cupConfig.knockoutWeeks.sfWeek) || 14,
      finalWeek: ko.finalWeek || (state.cupConfig && state.cupConfig.knockoutWeeks && state.cupConfig.knockoutWeeks.finalWeek) || 15
    };

    const board = document.createElement('div');
    board.className = 'cup-bracket-board';
    board.setAttribute('data-active-round', activeRound);
    board.innerHTML = `
      <div class="cup-bracket-round" data-round="r16">
        <div class="cup-bracket-round-title">Round of 16 (Week ${koWeeks.r16Week})</div>
        <div class="cup-bracket-matchups">
          ${r16TilesHtml}
        </div>
      </div>

      <div class="cup-bracket-round" data-round="qf">
        <div class="cup-bracket-round-title">Quarter-Finals (Week ${koWeeks.qfWeek})</div>
        <div class="cup-bracket-matchups">
          <div class="cup-bracket-tile">
            <div style="font-size:0.68rem; font-weight:700; color:var(--text-muted); margin-bottom:4px;">QF 1</div>
            <div class="cup-bracket-player" style="color:var(--text-muted);">Winner Match 1</div>
            <div class="cup-bracket-player" style="color:var(--text-muted);">Winner Match 2</div>
          </div>
          <div class="cup-bracket-tile">
            <div style="font-size:0.68rem; font-weight:700; color:var(--text-muted); margin-bottom:4px;">QF 2</div>
            <div class="cup-bracket-player" style="color:var(--text-muted);">Winner Match 3</div>
            <div class="cup-bracket-player" style="color:var(--text-muted);">Winner Match 4</div>
          </div>
          <div class="cup-bracket-tile">
            <div style="font-size:0.68rem; font-weight:700; color:var(--text-muted); margin-bottom:4px;">QF 3</div>
            <div class="cup-bracket-player" style="color:var(--text-muted);">Winner Match 5</div>
            <div class="cup-bracket-player" style="color:var(--text-muted);">Winner Match 6</div>
          </div>
          <div class="cup-bracket-tile">
            <div style="font-size:0.68rem; font-weight:700; color:var(--text-muted); margin-bottom:4px;">QF 4</div>
            <div class="cup-bracket-player" style="color:var(--text-muted);">Winner Match 7</div>
            <div class="cup-bracket-player" style="color:var(--text-muted);">Winner Match 8</div>
          </div>
        </div>
      </div>

      <div class="cup-bracket-round" data-round="sf">
        <div class="cup-bracket-round-title">Semi-Finals (Week ${koWeeks.sfWeek})</div>
        <div class="cup-bracket-matchups">
          <div class="cup-bracket-tile">
            <div style="font-size:0.68rem; font-weight:700; color:var(--text-muted); margin-bottom:4px;">SF 1</div>
            <div class="cup-bracket-player" style="color:var(--text-muted);">Winner QF 1</div>
            <div class="cup-bracket-player" style="color:var(--text-muted);">Winner QF 2</div>
          </div>
          <div class="cup-bracket-tile">
            <div style="font-size:0.68rem; font-weight:700; color:var(--text-muted); margin-bottom:4px;">SF 2</div>
            <div class="cup-bracket-player" style="color:var(--text-muted);">Winner QF 3</div>
            <div class="cup-bracket-player" style="color:var(--text-muted);">Winner QF 4</div>
          </div>
        </div>
      </div>

      <div class="cup-bracket-round" data-round="final">
        <div class="cup-bracket-round-title">Grand Final (Week ${koWeeks.finalWeek})</div>
        <div class="cup-bracket-matchups">
          <div class="cup-bracket-tile" style="border:2px solid #f59e0b;">
            <div style="font-size:0.68rem; font-weight:800; color:#d97706; margin-bottom:4px;">🏆 Cup Championship Match</div>
            <div class="cup-bracket-player" style="font-weight:700; color:var(--text-muted);">Winner SF 1</div>
            <div class="cup-bracket-player" style="font-weight:700; color:var(--text-muted);">Winner SF 2</div>
          </div>
        </div>
      </div>
    `;

    elements.cupBracketContainer.appendChild(board);
  }

  /**
   * Escape HTML to prevent XSS
   */
  function escapeHtml(str) {
    if (!str) return '';
    return String(str)
      .replace(/&/g, '&amp;')
      .replace(/</g, '&lt;')
      .replace(/>/g, '&gt;')
      .replace(/"/g, '&quot;')
      .replace(/'/g, '&#39;');
  }

  /**
   * Closes any open accordion rows across all tables
   */
  function closeAllAccordions() {
    document.querySelectorAll('.clickable-row.accordion-open').forEach(r => r.classList.remove('accordion-open'));
    document.querySelectorAll('.accordion-detail-row').forEach(d => d.remove());
  }

  /**
   * Resets all search inputs and view filters to default clean state
   */
  function resetAllSearchInputs(preservePlayer = false) {
    if (elements.leaderboardSearch) elements.leaderboardSearch.value = '';
    if (elements.weeklySearch) elements.weeklySearch.value = '';
    if (elements.eclecticSearch) elements.eclecticSearch.value = '';
    if (elements.magic2sSearch) elements.magic2sSearch.value = '';
    if (elements.handicapSearch) elements.handicapSearch.value = '';
    if (elements.lastmanSearch) elements.lastmanSearch.value = '';
    if (elements.parbingoSearch) elements.parbingoSearch.value = '';
    if (elements.cupSearch) elements.cupSearch.value = '';
    if (elements.fixturesSearch) elements.fixturesSearch.value = '';

    // Reset eclectic scoring mode to configured winner and clear sort
    syncEclecticSettingsControls();
    state.eclecticSortCol = null;
    state.eclecticSortDir = 'desc';

    // Reset bingo settings & winner mode to config
    syncBingoSettingsControls();


  }

  /* ==========================================================================
   * Course Hole Statistics Engine & View Renderer (Tab: Stats)
   * ========================================================================== */

  /**
   * Computes hole-by-hole scoring statistics across all competition rounds
   * 
   * @param {string|number} [filterWeek='all'] - 'all' or specific week number
   * @returns {Object|null} Aggregated hole statistics, metrics, and summary subtotals
   */
  function calculateCourseHoleStats(filterWeek = 'all') {
    if (!state.course || !Array.isArray(state.course.holes)) return null;
    const holes = state.course.holes;

    const holeStats = holes.map((h, idx) => ({
      hole: h.hole,
      name: h.name || COURSE_HOLE_NAMES[idx] || `Hole ${h.hole}`,
      par: h.par,
      si: h.si,
      totalGross: 0,
      count: 0,
      minGross: null,
      maxGross: null,
      eagles: 0,
      birdies: 0,
      pars: 0,
      bogeys: 0,
      doublesPlus: 0
    }));

    let totalRoundsAnalyzed = 0;
    const targetWeekNum = (filterWeek !== 'all' && filterWeek !== undefined && filterWeek !== null)
      ? parseInt(filterWeek, 10)
      : null;

    state.weeklyResults.forEach((roundList, w) => {
      if (targetWeekNum !== null && w !== targetWeekNum) return;
      if (!Array.isArray(roundList)) return;

      roundList.forEach(r => {
        if (!r || !Array.isArray(r.grossScores)) return;
        totalRoundsAnalyzed++;
        r.grossScores.forEach((g, idx) => {
          if (idx >= 18 || !holeStats[idx]) return;
          if (g !== null && g !== undefined && !isNaN(g) && g > 0) {
            const s = holeStats[idx];
            s.totalGross += g;
            s.count++;
            if (s.minGross === null || g < s.minGross) s.minGross = g;
            if (s.maxGross === null || g > s.maxGross) s.maxGross = g;

            const diff = g - s.par;
            if (diff <= -2) s.eagles++;
            else if (diff === -1) s.birdies++;
            else if (diff === 0) s.pars++;
            else if (diff === 1) s.bogeys++;
            else s.doublesPlus++;
          }
        });
      });
    });

    holeStats.forEach(s => {
      s.avgGross = s.count > 0 ? (s.totalGross / s.count) : 0;
      s.diffToPar = s.count > 0 ? (s.avgGross - s.par) : 0;
    });

    // Compute difficulty rankings (Rank 1 = hardest / highest diffToPar)
    const sortedHoles = [...holeStats].sort((a, b) => b.diffToPar - a.diffToPar || b.avgGross - a.avgGross);
    sortedHoles.forEach((item, idx) => {
      item.difficultyRank = idx + 1;
    });

    // Subtotals: Front 9 (OUT), Back 9 (IN), Total
    const front9 = holeStats.slice(0, 9);
    const back9 = holeStats.slice(9, 18);

    function summarizeSection(list) {
      const par = list.reduce((sum, h) => sum + h.par, 0);
      const totalGrossSum = list.reduce((sum, h) => sum + (h.count > 0 ? h.avgGross : h.par), 0);
      const diffSum = totalGrossSum - par;
      const totalScoresRecorded = list.reduce((sum, h) => sum + h.count, 0);
      const eagles = list.reduce((sum, h) => sum + h.eagles, 0);
      const birdies = list.reduce((sum, h) => sum + h.birdies, 0);
      const pars = list.reduce((sum, h) => sum + h.pars, 0);
      const bogeys = list.reduce((sum, h) => sum + h.bogeys, 0);
      const doublesPlus = list.reduce((sum, h) => sum + h.doublesPlus, 0);
      return {
        par,
        avgGross: totalGrossSum,
        diffToPar: diffSum,
        totalScoresRecorded,
        eagles,
        birdies,
        pars,
        bogeys,
        doublesPlus
      };
    }

    const outSummary = summarizeSection(front9);
    const inSummary = summarizeSection(back9);
    const totalSummary = summarizeSection(holeStats);

    const hardestHole = sortedHoles[0] || null;
    const easiestHole = sortedHoles[sortedHoles.length - 1] || null;

    return {
      holes: holeStats,
      outSummary,
      inSummary,
      totalSummary,
      hardestHole,
      easiestHole,
      totalRoundsAnalyzed,
      filterWeek
    };
  }

  /**
   * View: Course Statistics Renderer (Tab 9: Stats)
   */
  function renderStatsView() {
    if (!elements.statsTbody) return;

    // Subtitle indicator
    if (elements.statsSubtitle) {
      const resolved = getResolvedTabInfoText('tab-stats');
      elements.statsSubtitle.innerHTML = formatInfoTextHtml(resolved);
    }

    // Populate round filter selector if weeks available
    if (elements.statsRoundFilter) {
      const currentSelected = elements.statsRoundFilter.value || 'all';
      const expectedCount = 1 + (state.weeksData ? state.weeksData.length : 0);
      if (elements.statsRoundFilter.options.length !== expectedCount) {
        elements.statsRoundFilter.innerHTML = '<option value="all">All Rounds</option>';
        if (state.weeksData) {
          state.weeksData.forEach(w => {
            const opt = document.createElement('option');
            opt.value = String(w.weekNum);
            opt.textContent = `Week ${w.weekNum}`;
            elements.statsRoundFilter.appendChild(opt);
          });
        }
        elements.statsRoundFilter.value = currentSelected;
      }
    }

    const filterWeek = elements.statsRoundFilter ? elements.statsRoundFilter.value : 'all';
    const data = calculateCourseHoleStats(filterWeek);
    if (!data) return;

    // Synchronize sort indicators on table headers
    const sortThs = document.querySelectorAll('#stats-table th.sortable-th');
    sortThs.forEach(th => {
      const col = th.getAttribute('data-sort');
      const icon = th.querySelector('.sort-icon');
      if (state.statsSortCol === col) {
        th.classList.add('sort-active');
        if (icon) {
          icon.textContent = state.statsSortDir === 'desc' ? ' ▼' : ' ▲';
        }
      } else {
        th.classList.remove('sort-active');
        if (icon) {
          icon.textContent = '';
        }
      }
    });

    // 1. Render Top Summary Metric Cards
    if (elements.statsMetricsGrid) {
      const totalRounds = data.totalRoundsAnalyzed;
      const avgScore = data.totalSummary.avgGross.toFixed(2);
      const diffSign = data.totalSummary.diffToPar >= 0 ? '+' : '';
      const diffVal = `${diffSign}${data.totalSummary.diffToPar.toFixed(2)}`;

      const hardest = data.hardestHole;
      const easiest = data.easiestHole;

      const hardestDesc = hardest
        ? `Hole ${hardest.hole} (${hardest.name})`
        : '-';
      const hardestVal = hardest
        ? `${hardest.avgGross.toFixed(2)} (+${hardest.diffToPar.toFixed(2)})`
        : '-';

      const easiestDesc = easiest
        ? `Hole ${easiest.hole} (${easiest.name})`
        : '-';
      const easiestVal = easiest
        ? `${easiest.avgGross.toFixed(2)} (${easiest.diffToPar >= 0 ? '+' : ''}${easiest.diffToPar.toFixed(2)})`
        : '-';

      elements.statsMetricsGrid.innerHTML = `
        <div class="stat-card">
          <span class="stat-label">Course Scoring Average</span>
          <span class="stat-val">${avgScore}</span>
          <span style="font-size:0.8rem; color:var(--text-muted); font-weight:600; margin-top:0.2rem;">${diffVal} over Par ${data.totalSummary.par}</span>
        </div>
        <div class="stat-card">
          <span class="stat-label">Hardest Hole (#1)</span>
          <span class="stat-val" style="color:#b91c1c;">${escapeHtml(hardestDesc)}</span>
          <span style="font-size:0.8rem; color:#b91c1c; font-weight:700; margin-top:0.2rem;">Avg: ${hardestVal}</span>
        </div>
        <div class="stat-card">
          <span class="stat-label">Easiest Hole (#18)</span>
          <span class="stat-val" style="color:#15803d;">${escapeHtml(easiestDesc)}</span>
          <span style="font-size:0.8rem; color:#15803d; font-weight:700; margin-top:0.2rem;">Avg: ${easiestVal}</span>
        </div>
        <div class="stat-card">
          <span class="stat-label">Rounds Analyzed</span>
          <span class="stat-val" style="color:var(--text-dark);">${totalRounds}</span>
          <span style="font-size:0.8rem; color:var(--text-muted); font-weight:600; margin-top:0.2rem;">${filterWeek === 'all' ? 'All Rounds' : `Week ${filterWeek}`}</span>
        </div>
      `;
    }

    // Helper to format hole row HTML
    function buildHoleRow(s) {
      const avgDisplay = s.count > 0 ? s.avgGross.toFixed(2) : '-';
      let diffBadge = '-';
      if (s.count > 0) {
        const sign = s.diffToPar > 0 ? '+' : '';
        diffBadge = s.diffToPar === 0 ? 'E' : `${sign}${s.diffToPar.toFixed(2)}`;
      }

      let rankBadge = '-';
      let rankTitle = '';
      if (s.count > 0 && s.difficultyRank) {
        const diff = s.si - s.difficultyRank;
        let diffChip = '';
        if (diff > 0) {
          diffChip = ` <span class="rank-change-chip stats-rank-chip-up" title="${diff} place${diff === 1 ? '' : 's'} harder than Stroke Index ${s.si}">▲${diff}</span>`;
        } else if (diff < 0) {
          const absDiff = Math.abs(diff);
          diffChip = ` <span class="rank-change-chip stats-rank-chip-down" title="${absDiff} place${absDiff === 1 ? '' : 's'} easier than Stroke Index ${s.si}">▼${absDiff}</span>`;
        }
        rankBadge = `<span class="stats-rank-wrap"><span class="stats-rank-num">${s.difficultyRank}</span><span class="stats-rank-arrow">${diffChip}</span></span>`;
        const diffExplain = diff > 0
          ? `${diff} position${diff === 1 ? '' : 's'} harder than Stroke Index ${s.si}`
          : (diff < 0 ? `${Math.abs(diff)} position${Math.abs(diff) === 1 ? '' : 's'} easier than Stroke Index ${s.si}` : `matches Stroke Index ${s.si}`);
        rankTitle = `Difficulty Rank ${s.difficultyRank} (${diffExplain})`;
      }

      // Individual heatmap color class for each rank 1 to 18 (1 = hardest -> 18 = easiest)
      const hmClass = (s.count > 0 && s.difficultyRank >= 1 && s.difficultyRank <= 18)
        ? `stats-hm-rank-${s.difficultyRank}`
        : '';

      const totalBirdies = s.eagles + s.birdies;
      const birdiesDisplay = s.count > 0 ? totalBirdies : '-';
      const parsDisplay = s.count > 0 ? s.pars : '-';
      const bogeysDisplay = s.count > 0 ? s.bogeys : '-';
      const doublesDisplay = s.count > 0 ? s.doublesPlus : '-';

      return `
        <tr>
          <td class="text-center font-bold stats-hole-col">${s.hole}</td>
          <td class="text-left stats-name-col col-desktop-only">${escapeHtml(s.name)}</td>
          <td class="text-center stats-par-col col-desktop-only">${s.par}</td>
          <td class="text-center stats-si-col">${s.si}</td>
          <td class="text-center font-bold stats-rank-col ${hmClass}" title="${rankTitle}">${rankBadge}</td>
          <td class="text-center font-bold stats-avg-col ${hmClass}">${avgDisplay}</td>
          <td class="text-center font-bold stats-diff-col ${hmClass}">${diffBadge}</td>
          <td class="text-center stats-scores-col col-desktop-only">${s.count}</td>
          <td class="text-center stats-dist-col col-desktop-only">${birdiesDisplay}</td>
          <td class="text-center stats-dist-col col-desktop-only">${parsDisplay}</td>
          <td class="text-center stats-dist-col col-desktop-only">${bogeysDisplay}</td>
          <td class="text-center stats-dist-col col-desktop-only">${doublesDisplay}</td>
        </tr>
      `;
    }

    function buildFooterRow(rowClass, label, sub, scoresText) {
      const avgDisplay = sub.avgGross.toFixed(2);
      const diffSign = sub.diffToPar >= 0 ? '+' : '';
      const diffDisplay = `${diffSign}${sub.diffToPar.toFixed(2)}`;
      const totalBirdies = sub.eagles + sub.birdies;
      const countDisplay = scoresText !== undefined ? scoresText : sub.totalScoresRecorded;

      return `
        <tr class="${rowClass}">
          <td class="text-center font-bold stats-hole-col" style="font-size:0.92rem;">${escapeHtml(label)}</td>
          <td class="text-left stats-name-col col-desktop-only">-</td>
          <td class="text-center font-bold stats-par-col col-desktop-only">${sub.par}</td>
          <td class="text-center stats-si-col">-</td>
          <td class="text-center stats-rank-col">-</td>
          <td class="text-center font-bold stats-avg-col">${avgDisplay}</td>
          <td class="text-center stats-diff-col">${diffDisplay}</td>
          <td class="text-center font-bold stats-scores-col col-desktop-only">${countDisplay}</td>
          <td class="text-center stats-dist-col col-desktop-only font-bold">${totalBirdies}</td>
          <td class="text-center stats-dist-col col-desktop-only font-bold">${sub.pars}</td>
          <td class="text-center stats-dist-col col-desktop-only font-bold">${sub.bogeys}</td>
          <td class="text-center stats-dist-col col-desktop-only font-bold">${sub.doublesPlus}</td>
        </tr>
      `;
    }

    // 2. Sort 18 holes according to state.statsSortCol and state.statsSortDir
    const holesToSort = [...data.holes];
    const sortCol = state.statsSortCol || 'hole';
    const sortDir = state.statsSortDir || 'asc';
    const mult = sortDir === 'desc' ? -1 : 1;

    holesToSort.sort((a, b) => {
      let valA, valB;
      switch (sortCol) {
        case 'hole':
          valA = a.hole;
          valB = b.hole;
          break;
        case 'name':
          return mult * a.name.localeCompare(b.name);
        case 'par':
          valA = a.par;
          valB = b.par;
          break;
        case 'si':
          valA = a.si;
          valB = b.si;
          break;
        case 'avg':
          valA = a.count > 0 ? a.avgGross : 999;
          valB = b.count > 0 ? b.avgGross : 999;
          break;
        case 'diff':
          valA = a.count > 0 ? a.diffToPar : 999;
          valB = b.count > 0 ? b.diffToPar : 999;
          break;
        case 'rank':
          valA = a.difficultyRank || 999;
          valB = b.difficultyRank || 999;
          break;
        case 'scores':
          valA = a.count;
          valB = b.count;
          break;
        case 'birdies':
          valA = a.eagles + a.birdies;
          valB = b.eagles + b.birdies;
          break;
        case 'pars':
          valA = a.pars;
          valB = b.pars;
          break;
        case 'bogeys':
          valA = a.bogeys;
          valB = b.bogeys;
          break;
        case 'doubles':
          valA = a.doublesPlus;
          valB = b.doublesPlus;
          break;
        default:
          valA = a.hole;
          valB = b.hole;
      }
      if (valA < valB) return -1 * mult;
      if (valA > valB) return 1 * mult;
      return a.hole - b.hole;
    });

    let tbodyHtml = '';
    holesToSort.forEach(h => {
      tbodyHtml += buildHoleRow(h);
    });
    elements.statsTbody.innerHTML = tbodyHtml;

    // 3. Build Table Foot with OUT, IN, and TOTAL anchored at the bottom
    if (elements.statsTfoot) {
      let tfootHtml = '';
      tfootHtml += buildFooterRow('tfoot-out', 'OUT', data.outSummary);
      tfootHtml += buildFooterRow('tfoot-in', 'IN', data.inSummary);
      tfootHtml += buildFooterRow('tfoot-total', 'TOTAL', data.totalSummary, data.totalSummary.totalScoresRecorded);
      elements.statsTfoot.innerHTML = tfootHtml;
    }
  }

  /**
   * Resolve Cup stage for a given week number
   * Dynamically aligns with Cup startWeek, groupWeeks, and knockout schedule
   */
  function getCupStageForWeek(wNum, cupCfg) {
    const cfg = cupCfg || state.cupConfig || DEFAULT_CUP_CONFIG;
    if (!cfg) return null;
    const start = cfg.startWeek || 3;
    const groupWeeks = cfg.groupWeeks || 9;
    const ko = cfg.knockout || {};

    if (wNum >= start && wNum < start + groupWeeks) {
      const roundNum = wNum - start + 1;
      return {
        stage: `Cup Group Stage ${roundNum}`,
        shortStage: `Cup R${roundNum}`,
        isKnockout: false
      };
    }
    if (wNum === ko.roundOf16Week) {
      return {
        stage: 'Cup: Round of 16',
        shortStage: 'Cup R16',
        isKnockout: true
      };
    }
    if (wNum === ko.quarterFinalsWeek) {
      return {
        stage: 'Cup: Quarter-Finals',
        shortStage: 'Cup QF',
        isKnockout: true
      };
    }
    if (wNum === ko.semiFinalsWeek) {
      return {
        stage: 'Cup: Semi-Finals',
        shortStage: 'Cup SF',
        isKnockout: true
      };
    }
    if (wNum === ko.finalWeek) {
      return {
        stage: 'Cup: Final',
        shortStage: 'Cup Final',
        isKnockout: true
      };
    }
    return null;
  }

  /**
   * Tab 9: Fixtures & Schedule View Renderer
   * Renders the competition schedule, showing week number, stacked competitions,
   * format column (Col 3) with badges, date with (day) in brackets (Col 4), and confirmed winners.
   * Completed rows are clickable and jump directly to that week's Weekend Stableford sweep.
   */
  function renderFixturesView() {
    if (!elements.fixturesTbody) return;

    const cfg = state.fixturesConfig || DEFAULT_FIXTURES_CONFIG;
    const fixturesList = (cfg && Array.isArray(cfg.fixtures)) ? cfg.fixtures : [];
    const query = (elements.fixturesSearch && elements.fixturesSearch.value || '').trim().toLowerCase();
    const filter = state.fixturesFilter || 'upcoming';
    const season = state.fixturesSeason || 'winter';
    const dayFilter = state.fixturesDayFilter || 'Saturday';

    // 1. Update Season toggle button appearance (Fixed size, Capitalised, without 'season')
    if (elements.btnFixturesSeasonToggle) {
      const isWin = season === 'winter';
      elements.btnFixturesSeasonToggle.className = `fixtures-toggle-btn fixtures-season-btn ${isWin ? 'season-winter' : 'season-summer'}`;
      elements.btnFixturesSeasonToggle.textContent = isWin ? '❄️ WINTER' : '☀️ SUMMER';
      elements.btnFixturesSeasonToggle.title = isWin
        ? 'Current: Winter. Click to switch to Summer'
        : 'Current: Summer. Click to switch to Winter';
    }

    // 2. Update Status toggle button (Future by default, Completed when toggled) (Fixed size, Capitalised)
    if (elements.btnFixturesStatusToggle) {
      const isFuture = filter !== 'completed';
      elements.btnFixturesStatusToggle.className = `fixtures-toggle-btn fixtures-status-btn ${isFuture ? 'status-future' : 'status-completed'}`;
      elements.btnFixturesStatusToggle.textContent = isFuture ? 'FUTURE' : 'COMPLETED';
      elements.btnFixturesStatusToggle.title = isFuture
        ? 'Current: Future Fixtures. Click to view Completed'
        : 'Current: Completed Fixtures. Click to view Future';
    }

    // 3. Update Day cycle button (Locked to ALL in Winter to prevent layout bounce; Cycles SATURDAY ➔ WEDNESDAY ➔ OTHER ➔ ALL DAYS in Summer)
    if (elements.btnFixturesDayToggle) {
      elements.btnFixturesDayToggle.style.display = 'inline-flex';
      if (season === 'winter') {
        elements.btnFixturesDayToggle.disabled = true;
        elements.btnFixturesDayToggle.className = 'fixtures-toggle-btn fixtures-day-cycle-btn day-locked';
        elements.btnFixturesDayToggle.textContent = 'ALL';
        elements.btnFixturesDayToggle.title = 'All Winter fixtures shown (Day filter only applies to Summer)';
      } else {
        elements.btnFixturesDayToggle.disabled = false;
        let dayLabel = 'SATURDAY';
        if (dayFilter === 'all') dayLabel = 'ALL DAYS';
        else if (dayFilter === 'Saturday') dayLabel = 'SATURDAY';
        else if (dayFilter === 'Wednesday') dayLabel = 'WEDNESDAY';
        else if (dayFilter === 'other') dayLabel = 'OTHER';

        const isFiltered = dayFilter !== 'all';
        elements.btnFixturesDayToggle.className = `fixtures-toggle-btn fixtures-day-cycle-btn ${isFiltered ? 'day-filtered' : ''}`;
        elements.btnFixturesDayToggle.textContent = dayLabel;
        elements.btnFixturesDayToggle.title = `Current: ${dayLabel}. Click to cycle days (SATURDAY ➔ WEDNESDAY ➔ OTHER ➔ ALL DAYS)`;
      }
    }

    // Evaluate statuses, short year dates, Cup stages, stacked/inline competitions, and winners
    const processedFixtures = fixturesList.map(fix => {
      const wNum = fix.week;
      const fixSeason = fix.season || 'winter';
      const isWinter = fixSeason === 'winter';
      const weekResults = isWinter ? (state.weeklyResults.get(wNum) || []) : [];
      const hasScores = weekResults.length > 0;

      // Status determination: explicit completed in config, or dynamically derived if scores are present
      let status = fix.status || (hasScores ? 'completed' : 'upcoming');
      if (status === 'completed' || hasScores) {
        status = 'completed';
      } else {
        status = 'upcoming';
      }

      // Dynamic Cup stage resolution: ONLY for Winter Season!
      const cupInfo = isWinter ? (getCupStageForWeek(wNum, state.cupConfig || DEFAULT_CUP_CONFIG) ||
        (fix.cupStage ? {
          stage: fix.cupStage,
          shortStage: fix.cupStage.replace(/Group Stage/i, 'Grp').replace(/Round /i, 'R'),
          isKnockout: /knockout|quarter|semi|final/i.test(fix.cupStage)
        } : null)) : null;

      // Stacked/inline competitions resolution:
      let comps = [];
      if (Array.isArray(fix.competitions) && fix.competitions.length > 0) {
        comps = fix.competitions.map(c => ({
          ...c,
          format: c.format || fix.format || 'Nett Strokeplay',
          isCup: isWinter && (c.isCup || (cupInfo && /matchplay/i.test(c.format || fix.format))),
          isKnockout: isWinter && (c.isKnockout || (cupInfo && cupInfo.isKnockout)),
          isMedal: /^medal$/i.test((c.name || '').trim())
        }));
      } else if (isWinter && cupInfo) {
        comps = [
          { name: fix.name, format: 'Stableford', isCup: false, isKnockout: false, isMedal: false },
          { name: cupInfo.stage, format: 'Matchplay', isCup: true, isKnockout: cupInfo.isKnockout, cupWeek: wNum, isMedal: false }
        ];
      } else {
        comps = [
          { name: fix.name, format: fix.format || 'Stableford', isCup: false, isKnockout: false, isMedal: /^medal$/i.test((fix.name || '').trim()) }
        ];
      }

      // Winner determination: explicit override in config, or dynamically 1st place in weekly results (winter only)
      let winnerName = fix.winner || '';
      let winnerPts = null;
      if (!winnerName && hasScores && isWinter) {
        const topPlayer = weekResults[0];
        if (topPlayer) {
          winnerName = topPlayer.name || '';
          winnerPts = (typeof topPlayer.stablefordTotal === 'number')
            ? topPlayer.stablefordTotal
            : ((typeof topPlayer.points === 'number') ? topPlayer.points : null);
        }
      }

      // Format date with short year (e.g. 2026 -> 26, 2027 -> 27) and show only 1st day for ranges
      const rawDate = fix.date || '';
      let formattedDate = rawDate.replace(/\b20(\d{2})\b/g, '$1');
      if (formattedDate.includes('-') || formattedDate.includes('–')) {
        formattedDate = formattedDate.split(/\s*[-–]\s*/)[0].trim();
      }
      const dayText = fix.day || (rawDate.includes('-') ? 'Weekend' : '');

      return {
        ...fix,
        date: formattedDate,
        day: dayText,
        season: fixSeason,
        competitions: comps,
        cupInfo,
        cupStageText: cupInfo ? cupInfo.stage : '',
        status,
        hasScores,
        winnerName,
        winnerPts
      };
    });

    // 1. Filter by Season: strictly show either Winter or Summer
    const seasonScoped = processedFixtures.filter(f => f.season === season);

    // 2. Filter by Day (only in Summer; Winter is always all days)
    let dayScoped = seasonScoped;
    if (season === 'summer') {
      if (dayFilter === 'Saturday') {
        dayScoped = dayScoped.filter(f => f.day === 'Saturday');
      } else if (dayFilter === 'Wednesday') {
        dayScoped = dayScoped.filter(f => f.day === 'Wednesday');
      } else if (dayFilter === 'other') {
        dayScoped = dayScoped.filter(f => f.day !== 'Saturday' && f.day !== 'Wednesday');
      }
    }

    const completedCount = dayScoped.filter(f => f.status === 'completed').length;
    const upcomingCount = dayScoped.length - completedCount;

    // Apply header subtitle with dynamic count tokens
    if (elements.fixturesSubtitle) {
      const seasonName = season === 'winter' ? 'Winter Season Schedule • 20 Weekly Winter Sweeps' : 'Summer Season Schedule • 32 Summer Weeks';
      elements.fixturesSubtitle.innerHTML = formatInfoTextHtml(getResolvedTabInfoText('tab-fixtures', {
        completedCount: completedCount,
        upcomingCount: upcomingCount,
        totalWeeks: dayScoped.length,
        season: seasonName
      }));
    }

    // 3. Filter by status (Future by default, or Completed when toggled)
    let displayList = dayScoped;
    if (filter === 'completed') {
      displayList = displayList.filter(f => f.status === 'completed');
    } else {
      displayList = displayList.filter(f => f.status !== 'completed');
    }

    // 4. Filter by search query
    if (query) {
      displayList = displayList.filter(f => {
        const compNames = f.competitions.map(c => `${c.name} ${c.format}`).join(' ');
        const text = `${f.week} ${compNames} ${f.date} ${f.day || ''} ${f.season || ''} ${f.winnerName || ''}`.toLowerCase();
        return text.includes(query);
      });
    }

    // Render table rows
    if (displayList.length === 0) {
      elements.fixturesTbody.innerHTML = `
        <tr>
          <td colspan="6" class="empty-state">No fixtures found matching your criteria.</td>
        </tr>
      `;
      return;
    }

    let lastRenderedWeek = null;
    elements.fixturesTbody.innerHTML = displayList.map(f => {
      const isCompleted = f.status === 'completed';
      const showWeek = (f.week !== lastRenderedWeek);
      lastRenderedWeek = f.week;
      const weekBadgeClass = `badge-week ${isCompleted && f.season === 'winter' ? 'badge-week-completed' : ''}`;
      const weekContent = showWeek ? `<span class="${weekBadgeClass}" title="Week ${f.week}">${f.week}</span>` : '';
      const weekCellClass = showWeek ? 'fixture-week-col' : 'fixture-week-col week-col-empty';

      let winnerHtml = '<span class="text-muted">—</span>';
      if (f.winnerName) {
        const ptsBadge = f.winnerPts !== null ? `<span class="fixture-winner-pts">(${f.winnerPts} pts)</span>` : '';
        winnerHtml = `
          <div class="fixture-winner-wrapper">
            <span class="fixture-winner-text" title="1st Place Winner">🏆 <strong>${escapeHtml(f.winnerName)}</strong> ${ptsBadge}</span>
          </div>
        `;
      } else {
        winnerHtml = '<div class="fixture-winner-wrapper"><span class="text-muted">—</span></div>';
      }

      // Build inline competitions (Col 4) - wrap single and multi event days in the same pill wrapper
      const compsHtml = f.competitions.map(c => {
        if (c.isMedal) {
          return `
            <div class="fixture-comp-item">
              <span class="comp-pill comp-pill-medal" title="Medal">🏅</span>
            </div>
          `;
        }
        return `
          <div class="fixture-comp-item">
            <span class="comp-pill">${escapeHtml(c.name)}</span>
          </div>
        `;
      }).join('');

      const renderedComps = `<div class="day-multi-comp-wrapper">${compsHtml}</div>`;

      // Build inline formats (Col 5) - unique format badges for that day
      let rawFormats = [];
      if (Array.isArray(f.competitions) && f.competitions.length > 0) {
        if (f.competitions.length === 1 && f.format) {
          rawFormats = [f.format];
        } else {
          rawFormats = f.competitions.map(c => c.format || f.format).filter(Boolean);
        }
      }
      if (rawFormats.length === 0 && f.format) {
        rawFormats = f.format.split(/[•·/]/).map(s => s.trim()).filter(Boolean);
      }
      const uniqueFormats = [...new Set(rawFormats)];
      const formatsHtml = uniqueFormats.map(fmt => {
        const badgeClass = getFormatBadgeClass(fmt);
        return `
          <div class="fixture-format-item">
            <span class="format-badge ${badgeClass}">${escapeHtml(fmt)}</span>
          </div>
        `;
      }).join('');

      const renderedFormats = `<div class="day-multi-format-wrapper">${formatsHtml}</div>`;

      const rowClass = (isCompleted && f.season === 'winter') ? 'fixture-row fixture-completed-row clickable-row' : 'fixture-row';
      const clickableAttr = (isCompleted && f.season === 'winter') ? `data-clickable="true" data-week="${f.week}" title="Click to view Week ${f.week} Weekend Stableford"` : '';

      return `
        <tr class="${rowClass}" ${clickableAttr}>
          <td class="text-center font-bold ${weekCellClass}">${weekContent}</td>
          <td class="fixture-date-col">
            <span class="fixture-date">${escapeHtml(f.date)}</span>
          </td>
          <td class="fixture-day-col">
            <span class="fixture-day-text">${escapeHtml(f.day || '')}</span>
          </td>
          <td class="font-bold fixture-name-col">
            <div class="fixture-competitions-stack">
              ${renderedComps}
            </div>
          </td>
          <td class="fixture-format-col">
            <div class="fixture-formats-stack">
              ${renderedFormats}
            </div>
          </td>
          <td class="fixture-winner-col">${winnerHtml}</td>
        </tr>
      `;
    }).join('');
  }

  /**
   * Re-renders a specific view tab
   */
  function renderTab(tabId) {
    if (!state.weeksData || state.weeksData.length === 0) return;
    switch (tabId) {
      case 'tab-leaderboard':
        renderLeaderboardView();
        break;
      case 'tab-weekly':
        renderWeeklyView();
        break;
      case 'tab-eclectic':
        renderEclecticView();
        break;
      case 'tab-magic2s':
        renderMagic2sView();
        break;
      case 'tab-lastman':
        renderLastManView();
        break;
      case 'tab-parbingo':
        renderParBingoView();
        break;
      case 'tab-cup':
        renderCupView();
        break;
      case 'tab-stats':
        renderStatsView();
        break;
      case 'tab-fixtures':
        renderFixturesView();
        break;
    }
  }

  /**
   * Unified Tab Activation (Desktop Tab Buttons & Mobile Dropdown)
   * Resets open accordions and search inputs to default when switching between screens.
   */
  function activateTab(targetTab, preservePlayer = false) {
    if (!targetTab) return;
    const prevTab = state.activeTab;
    state.activeTab = targetTab;

    const isTabSwitch = prevTab !== targetTab;

    if (isTabSwitch || !preservePlayer) {
      // 1. Close any open accordions across all screens
      closeAllAccordions();

      // 2. Reset search inputs across all screens
      resetAllSearchInputs(preservePlayer);

      // 3. Reset Winter League, Eclectic & Weekly sorting to natural Pos ranking
      if (state.leaderboardSortCol !== null) {
        state.leaderboardSortCol = null;
        state.leaderboardSortDir = 'desc';
      }
      if (state.eclecticSortCol !== null) {
        state.eclecticSortCol = null;
        state.eclecticSortDir = 'desc';
      }
      if (state.weeklySortCol !== null) {
        state.weeklySortCol = null;
        state.weeklySortDir = 'desc';
      }

      // 4. Re-render the target view to guarantee clean default state
      renderTab(targetTab);
    }

    elements.tabButtons.forEach(b => {
      b.classList.toggle('active', b.getAttribute('data-tab') === targetTab);
    });
    elements.viewPanels.forEach(p => {
      p.classList.toggle('active', p.id === targetTab);
    });
    if (elements.mobileTabSelect) {
      let opt = elements.mobileTabSelect.querySelector(`option[value="${targetTab}"]`);
      if (!opt) {
        const tDef = ALL_TABS.find(t => t.id === targetTab);
        if (tDef) {
          opt = document.createElement('option');
          opt.value = tDef.id;
          opt.textContent = `${tDef.icon} ${tDef.name}`.trim();
          elements.mobileTabSelect.appendChild(opt);
        }
      }
      if (opt && elements.mobileTabSelect.value !== targetTab) {
        elements.mobileTabSelect.value = targetTab;
      }
    }

    // Auto-hide empty controls bar on mobile if none of its controls are visible
    updateMobileControlsBarVisibility();
  }

  /**
   * Universal URL Tab Aliases for direct testing & address bar routing
   */
  const TAB_URL_ALIASES = {
    'weekly': 'tab-weekly',
    'tab-weekly': 'tab-weekly',
    'weekend': 'tab-weekly',
    'sweep': 'tab-weekly',

    'leaderboard': 'tab-leaderboard',
    'tab-leaderboard': 'tab-leaderboard',
    'league': 'tab-leaderboard',
    'winterleague': 'tab-leaderboard',

    'eclectic': 'tab-eclectic',
    'tab-eclectic': 'tab-eclectic',

    'magic2s': 'tab-magic2s',
    'tab-magic2s': 'tab-magic2s',
    'magic': 'tab-magic2s',

    'lastman': 'tab-lastman',
    'tab-lastman': 'tab-lastman',
    'lms': 'tab-lastman',

    'bingo': 'tab-parbingo',
    'parbingo': 'tab-parbingo',
    'tab-parbingo': 'tab-parbingo',


    'cup': 'tab-cup',
    'tab-cup': 'tab-cup',
    'wintercup': 'tab-cup',

    'stats': 'tab-stats',
    'coursestats': 'tab-stats',
    'tab-stats': 'tab-stats',

    'fixtures': 'tab-fixtures',
    'schedule': 'tab-fixtures',
    'tab-fixtures': 'tab-fixtures'
  };

  /**
   * Resolves target tab ID from browser URL path, search params or hash
   */
  function resolveRequestedTabFromUrl() {
    const path = (window.location.pathname || '').replace(/\/+$/, '');
    if (path.endsWith('/cup')) return 'tab-cup';

    const searchParam = new URLSearchParams(window.location.search).get('tab');
    if (searchParam && TAB_URL_ALIASES[searchParam.toLowerCase()]) {
      return TAB_URL_ALIASES[searchParam.toLowerCase()];
    }

    const rawHash = (window.location.hash || '').replace(/^#+/, '').trim().toLowerCase();
    if (rawHash && TAB_URL_ALIASES[rawHash]) {
      return TAB_URL_ALIASES[rawHash];
    }
    if (rawHash && document.getElementById(rawHash)) {
      return rawHash;
    }
    return null;
  }

  /**
   * Navigation Tabs, Visibility & Dynamic Ordering Engine
   */
  const ALL_TABS = [
    { id: 'tab-leaderboard', name: 'LEAGUE', icon: '🏆', defaultOrder: 1 },
    { id: 'tab-weekly', name: 'STABLEFORD', icon: '📅', defaultOrder: 2 },
    { id: 'tab-eclectic', name: 'ECLECTIC', icon: '🎯', defaultOrder: 3 },
    { id: 'tab-magic2s', name: 'MAGIC 2\'S', icon: '🪄', defaultOrder: 4 },
    { id: 'tab-lastman', name: 'LAST MAN STANDING', icon: '⚔️', defaultOrder: 5 },
    { id: 'tab-parbingo', name: 'BINGO', icon: '🎱', defaultOrder: 6 },
    { id: 'tab-cup', name: 'CUP', icon: '🏆', defaultOrder: 7 },
    { id: 'tab-stats', name: 'STATS', icon: '📊', defaultOrder: 8 },
    { id: 'tab-fixtures', name: 'FIXTURES', icon: '🗓️', defaultOrder: 9 }
  ];

  function getTabVisibilityConfig(tabId) {
    if (!state.tabsConfig) return null;
    const map = state.tabsConfig.tabs || state.tabsConfig;
    return map[tabId] || null;
  }

  function isTabHiddenOnDesktop(tabId) {
    if (tabId === resolveRequestedTabFromUrl()) {
      return false; // allow testing / direct link access
    }
    const cfg = getTabVisibilityConfig(tabId);
    if (!cfg) return false;
    return Boolean(cfg.hideDesktop || cfg.hideOnDesktop);
  }

  function isTabHiddenOnMobile(tabId) {
    if (tabId === resolveRequestedTabFromUrl()) {
      return false; // allow testing / direct link access
    }
    const cfg = getTabVisibilityConfig(tabId);
    if (!cfg) return false;
    return Boolean(cfg.hideMobile || cfg.hideOnMobile);
  }

  /**
   * Computes the ordered tab definitions based on config/tabs.json (explicit 'order' or key sequence).
   */
  function getOrderedTabs() {
    const rawMap = (state.tabsConfig && (state.tabsConfig.tabs || state.tabsConfig)) || {};
    const keysInConfig = Object.keys(rawMap);

    const knownIds = new Set(ALL_TABS.map(t => t.id));
    const mergedTabs = [...ALL_TABS];

    // Automatically discover and include all new tabs present in tabs.json
    keysInConfig.forEach(key => {
      if (!key.startsWith('tab-') || key === 'tab-player') return;
      if (!knownIds.has(key)) {
        const cfg = rawMap[key] || {};
        mergedTabs.push({
          id: key,
          name: cfg.name || key.replace(/^tab-/, '').replace(/\b\w/g, c => c.toUpperCase()),
          icon: (cfg.icon && cfg.icon !== '??' && cfg.icon !== '?') ? cfg.icon : '📌',
          defaultOrder: typeof cfg.order === 'number' ? cfg.order : mergedTabs.length + 1
        });
        knownIds.add(key);
      }
    });

    const list = mergedTabs.map(base => {
      const cfg = rawMap[base.id] || {};
      const name = cfg.name || base.name;
      const icon = (cfg.icon && cfg.icon !== '??' && cfg.icon !== '?') ? cfg.icon : base.icon;
      let order = base.defaultOrder;
      if (typeof cfg.order === 'number') {
        order = cfg.order;
      } else if (keysInConfig.includes(base.id)) {
        order = keysInConfig.indexOf(base.id) + 1;
      }
      return {
        id: base.id,
        name: name,
        icon: icon,
        label: `${icon} ${name}`.trim(),
        order: order
      };
    });

    list.sort((a, b) => a.order - b.order);
    return list;
  }

  const SUBTITLE_ID_MAP = {
    'tab-weekly': 'weekly-subtitle',
    'tab-leaderboard': 'leaderboard-subtitle',
    'tab-eclectic': 'eclectic-subtitle',
    'tab-magic2s': 'magic2s-subtitle',
    'tab-lastman': 'lastman-subtitle',
    'tab-parbingo': 'parbingo-subtitle',
    'tab-cup': 'cup-subtitle',
    'tab-stats': 'stats-subtitle',
    'tab-fixtures': 'fixtures-subtitle'
  };

  /**
   * Formats an evaluated info text string into responsive HTML.
   * Multi-line text (separated by \n) is wrapped in <span class="info-line"> elements,
   * separated by <span class="info-line-sep"> • </span> so desktop renders lines as separate blocks
   * and mobile renders them seamlessly on a single line.
   * 
   * @param {string} text - Raw evaluated text
   * @returns {string} Responsive HTML string
   */
  /**
   * Formats an evaluated info text string into responsive HTML.
   * - In desktop view, shows all info on a single line.
   * - Where a {/} is used, interprets this as a line break in mobile view, hiding the {/} in both views.
   * - In mobile view, does not show • if it comes at the start of a line.
   */
  function formatInfoTextHtml(text) {
    if (!text) return '';
    const rawText = String(text);
    const rawSegments = rawText.split(/\{\/\}|\r?\n/).map(s => s.trim()).filter(Boolean);
    if (rawSegments.length === 0) return '';

    let html = '';
    rawSegments.forEach((seg, idx) => {
      // In the segment, strip any leading bullet • and whitespace for mobile line start
      const cleanSeg = seg.replace(/^[•\s\u2022\u25cf\-]+/, '').trim();
      if (!cleanSeg) return;

      if (idx > 0) {
        // Desktop separator: show the bullet dot between segments on the single line
        // Mobile line break: break to new line without the bullet
        html += '<span class="info-sep-desktop"> • </span><span class="info-br-mobile"><br></span>';
      }
      html += `<span class="info-line">${escapeHtml(cleanSeg)}</span>`;
    });

    return html;
  }

  /**
   * Helper to format money for tokens without redundant .00 decimals
   * (e.g. £88 instead of £88.00, but £26.40 preserved when decimal is needed)
   */
  function formatMoneyToken(val) {
    const num = Number(val) || 0;
    if (Math.abs(num - Math.round(num)) < 0.001) {
      return `£${Math.round(num)}`;
    }
    return `£${num.toFixed(2)}`;
  }

  /**
   * Resolve dynamic info bar template for a tab
   * Evaluates custom infoText configured in config/tabs.json and replaces standardized dynamic tokens:
   *
   * tab-weekly:
   *   {sweep_entrants} -> e.g. "44"
   *   {sweep_pot} -> e.g. "£88"
   *   {sweep_1st_pize} or {sweep_1st_prize} -> e.g. "£44"
   *   {sweep_2nd_pize} or {sweep_2nd_prize} -> e.g. "£26.40"
   *   {sweep_3rd_pize} or {sweep_3rd_prize} -> e.g. "£17.60"
   *
   * tab-leaderboard:
   *   {league_players_active_week} -> e.g. "44"
   *
   * tab-magic2s:
   *   {twos_pot} -> e.g. "£44"
   *
   * tab-lastman:
   *   {active_hole} -> e.g. "10"
   *   {alive_count} or {alive count} -> e.g. "44"
   *   {total_count} or {total count} -> e.g. "50"
   *   {next_hole} -> e.g. "14"
   *
   * tab-fixtures:
   *   {completed_count} -> e.g. "2"
   *   {remaining_count} -> e.g. "18"
   *   {total_weeks} -> e.g. "20"
   * 
   * @param {string} tabId - e.g. 'tab-weekly', 'tab-leaderboard', etc.
   * @param {Object} [context] - Optional active round / week data
   * @returns {string} Evaluated text string
   */
  function getResolvedTabInfoText(tabId, context = {}) {
    const rawTabs = state.tabsConfig && (state.tabsConfig.tabs || state.tabsConfig);
    const tabCfg = (rawTabs && rawTabs[tabId]) || DEFAULT_TABS_CONFIG[tabId];
    let template = (tabCfg && typeof tabCfg.infoText === 'string') ? tabCfg.infoText : '';
    if (!template && DEFAULT_TABS_CONFIG[tabId]) {
      template = DEFAULT_TABS_CONFIG[tabId].infoText || '';
    }
    if (!template) return '';

    // Determine the active / contextual week number
    const activeWeekNum = (context.weekNum !== undefined && context.weekNum !== null && !isNaN(context.weekNum))
      ? parseInt(context.weekNum, 10)
      : (
          (tabId === 'tab-weekly' && state.selectedWeek) ? parseInt(state.selectedWeek, 10) :
          (tabId === 'tab-leaderboard' && state.leaderboardWeek) ? parseInt(state.leaderboardWeek, 10) :
          (tabId === 'tab-magic2s' && state.magic2sWeek) ? parseInt(state.magic2sWeek, 10) :
          (tabId === 'tab-lastman' && state.lastmanWeek) ? parseInt(state.lastmanWeek, 10) :
          (state.latestWeek || 1)
        );

    // Results & Player counts for activeWeekNum
    const results = (context.results && Array.isArray(context.results))
      ? context.results
      : (state.weeklyResults ? (state.weeklyResults.get(activeWeekNum) || []) : []);
    const entrantsCount = results.length;
    const leaguePlayerCount = results.filter(r => r && r.inLeague).length;

    // Stableford / Sweep calculations for activeWeekNum
    const sweepCfg = (state.prizesConfig && state.prizesConfig.sweep) ? state.prizesConfig.sweep : DEFAULT_PRIZES_CONFIG.sweep;
    const sweepFee = (sweepCfg && typeof sweepCfg.entryFee === 'number') ? sweepCfg.entryFee : 2.00;
    const totalPot = entrantsCount * sweepFee;

    let prizePcts = [];
    const tiers = (sweepCfg && Array.isArray(sweepCfg.tiers)) ? sweepCfg.tiers : [
      { minEntrants: 16, shares: [0.50, 0.30, 0.20] },
      { minEntrants: 10, shares: [0.65, 0.35] }
    ];
    for (const t of tiers) {
      if (entrantsCount >= t.minEntrants) {
        prizePcts = t.shares;
        break;
      }
    }
    if (prizePcts.length === 0 && entrantsCount > 0) {
      prizePcts = [1.00];
    }

    const p1Amount = prizePcts[0] ? (totalPot * prizePcts[0]) : 0;
    const p2Amount = prizePcts[1] ? (totalPot * prizePcts[1]) : 0;
    const p3Amount = prizePcts[2] ? (totalPot * prizePcts[2]) : 0;

    const p1Str = p1Amount > 0 ? formatMoneyToken(p1Amount) : '-';
    const p2Str = p2Amount > 0 ? formatMoneyToken(p2Amount) : '-';
    const p3Str = p3Amount > 0 ? formatMoneyToken(p3Amount) : '-';
    const potStr = formatMoneyToken(totalPot);

    // Magic 2's pot calculation for activeWeekNum
    let twosPotStr = '-';
    if (typeof getMagic2sForWeek === 'function') {
      const potData = getMagic2sForWeek(activeWeekNum);
      const potAmount = potData ? (potData.totalAvailablePot || 0) : 0;
      twosPotStr = formatMoneyToken(potAmount);
    }

    // Last Man Standing calculations for activeWeekNum
    const lmsData = (context.data && context.data.players)
      ? context.data
      : ((typeof calculateLastManStanding === 'function') ? calculateLastManStanding(activeWeekNum) : null);
    const lmsTotalWeeks = context.totalWeeks || (lmsData && lmsData.simulatedWeek) || activeWeekNum;
    const lmsCfg = (lmsData && lmsData.config) || state.lastmanConfig || DEFAULT_LASTMAN_CONFIG;
    const activeHoleObj = lmsTotalWeeks > 0
      ? getTargetHoleForWeek(lmsTotalWeeks, lmsCfg.holeOrder)
      : getTargetHoleForWeek(1, lmsCfg.holeOrder);
    const activeHoleNum = activeHoleObj ? activeHoleObj.hole : 1;
    const lmsAliveCount = (lmsData && typeof lmsData.aliveCount === 'number') ? lmsData.aliveCount : 0;
    const lmsTotalCount = (lmsData && typeof lmsData.totalCount === 'number')
      ? lmsData.totalCount
      : (lmsData && lmsData.players ? lmsData.players.length : 0);

    const nextWeekNum = lmsTotalWeeks + 1;
    const nextHoleObj = getTargetHoleForWeek(nextWeekNum, lmsCfg.holeOrder);
    const nextHoleNum = nextHoleObj ? nextHoleObj.hole : (activeHoleNum + 1);

    // Fixtures calculations
    const fixCfg = state.fixturesConfig || DEFAULT_FIXTURES_CONFIG;
    const fixList = (fixCfg && Array.isArray(fixCfg.fixtures)) ? fixCfg.fixtures : [];
    let fixCompletedCount = 0;
    fixList.forEach(f => {
      const hasScores = (state.weeklyResults && state.weeklyResults.get(f.week) || []).length > 0;
      if (f.status === 'completed' || hasScores) fixCompletedCount++;
    });
    const totalWeeks = context.totalWeeks !== undefined ? context.totalWeeks : (fixCfg.totalWeeks || fixList.length || 20);
    const completed = context.completedCount !== undefined ? context.completedCount : fixCompletedCount;
    const remaining = Math.max(0, totalWeeks - completed);

    // --- UNIVERSAL TOKEN REPLACEMENTS (AVAILABLE ON ANY SCREEN) ---

    // Active Week number: {active_week_number}, {active_week_num}, {week_number}, {active_week_no}
    template = template.replace(/\{active_week_number\}|\{active_week_num\}|\{week_number\}|\{active_week_no\}/gi, String(activeWeekNum));

    // Stableford / Sweep tokens
    template = template.replace(/\{sweep_entrants\}|\{number of entrants\}|\{entrants\}/gi, String(entrantsCount));
    template = template.replace(/\{league_players_active_week\}|\{number of players in the active week\}|\{number of players\}|\{players in active week\}/gi, String(leaguePlayerCount));
    template = template.replace(/\{sweep_pot\}|\{sweep pot\}/gi, potStr);
    template = template.replace(/\{sweep_1st_pize\}|\{sweep_1st_prize\}|\{1st prize\}/gi, p1Str);
    template = template.replace(/\{sweep_2nd_pize\}|\{sweep_2nd_prize\}|\{2nd prize\}/gi, p2Str);
    template = template.replace(/\{sweep_3rd_pize\}|\{sweep_3rd_prize\}|\{3rd prize\}/gi, p3Str);

    // Magic 2's tokens
    template = template.replace(/\{twos_pot\}|\{prize pot\}/gi, twosPotStr);

    // Last Man Standing tokens
    template = template.replace(/\{active_hole\}|\{weeks active hole\}|\{active hole\}/gi, String(activeHoleNum));
    template = template.replace(/\{next_hole\}|\{next hole\}|\{next week\}|\{next hole is\}/gi, String(nextHoleNum));
    template = template.replace(/\{alive_count\}|\{alive count\}/gi, String(lmsAliveCount));
    template = template.replace(/\{total_count\}|\{total count\}/gi, String(lmsTotalCount));
    template = template.replace(/\{(?:x|\d+)\s+of\s+(?:\d+|total|50)(?:\s+players\s+still\s+standing)?\}|\{alive of total\}/gi, `${lmsAliveCount} of ${lmsTotalCount}`);
    template = template.replace(/\{players still standing\}|\{number of players(?:\s+still\s+standing)?\}/gi, `${lmsAliveCount} of ${lmsTotalCount}`);

    // Fixtures tokens
    template = template.replace(/\{completed_count\}|\{completed count\}/gi, String(completed));
    template = template.replace(/\{remaining_count\}|\{remaining count\}/gi, String(remaining));
    template = template.replace(/\{total_weeks\}|\{total weeks\}/gi, String(totalWeeks));

    // Handle legacy {active week} token:
    // In Last Man Standing, {active week} was requested to map to active_hole.
    // In all other screens, it maps to the activeWeekNum.
    if (tabId === 'tab-lastman') {
      template = template.replace(/\{active_week\}|\{active week\}/gi, String(activeHoleNum));
    } else {
      template = template.replace(/\{active_week\}|\{active week\}/gi, String(activeWeekNum));
    }

    // Contextual generic currency fallback tokens
    if (tabId === 'tab-magic2s') {
      template = template.replace(/\{£x\}|\{x\}/gi, twosPotStr);
    } else {
      template = template.replace(/\{£x\}|\{x\}/gi, potStr);
    }

    return template;
  }

  /**
   * Dynamically applies font size, colour, and font family configuration options
   * for information sections across desktop and mobile viewports.
   */
  function applyInfoStyles() {
    const rawMap = state.tabsConfig && (state.tabsConfig.tabs || state.tabsConfig);
    const styles = (state.tabsConfig && state.tabsConfig.infoStyles) || (rawMap && rawMap.infoStyles) || {};
    const desktop = styles.desktop || {};
    const mobile = styles.mobile || {};

    const root = document.documentElement;
    if (desktop.fontSize || desktop.size) {
      root.style.setProperty('--info-desktop-size', desktop.fontSize || desktop.size);
    }
    if (desktop.color || desktop.colour) {
      root.style.setProperty('--info-desktop-color', desktop.color || desktop.colour);
    }
    if (desktop.fontFamily || desktop.font) {
      root.style.setProperty('--info-desktop-font', desktop.fontFamily || desktop.font);
    }
    if (desktop.fontWeight || desktop.weight) {
      root.style.setProperty('--info-desktop-weight', desktop.fontWeight || desktop.weight);
    }

    if (mobile.fontSize || mobile.size) {
      root.style.setProperty('--info-mobile-size', mobile.fontSize || mobile.size);
    }
    if (mobile.color || mobile.colour) {
      root.style.setProperty('--info-mobile-color', mobile.color || mobile.colour);
    }
    if (mobile.fontFamily || mobile.font) {
      root.style.setProperty('--info-mobile-font', mobile.fontFamily || mobile.font);
    }
    if (mobile.fontWeight || mobile.weight) {
      root.style.setProperty('--info-mobile-weight', mobile.fontWeight || mobile.weight);
    }
  }

  function applyTabSubtitles() {
    const isMobile = window.innerWidth <= 1024;
    Object.keys(SUBTITLE_ID_MAP).forEach(tabId => {
      const elId = SUBTITLE_ID_MAP[tabId];
      const el = document.getElementById(elId);
      if (!el) return;
      const text = getResolvedTabInfoText(tabId);
      if (text) {
        el.innerHTML = formatInfoTextHtml(text);
      }
      const tCfg = getTabVisibilityConfig(tabId);
      if (tCfg && tCfg.infoStyles) {
        const s = isMobile ? (tCfg.infoStyles.mobile || {}) : (tCfg.infoStyles.desktop || {});
        if (s.fontSize || s.size) el.style.fontSize = s.fontSize || s.size;
        if (s.color || s.colour) el.style.color = s.color || s.colour;
        if (s.fontFamily || s.font) el.style.fontFamily = s.fontFamily || s.font;
        if (s.fontWeight || s.weight) el.style.fontWeight = s.fontWeight || s.weight;
      }
    });
  }

  function applyMobileUiOptions() {
    const rawMap = state.tabsConfig && (state.tabsConfig.tabs || state.tabsConfig);
    const mOpts = (state.tabsConfig && state.tabsConfig.mobileOptions) || (rawMap && rawMap.mobileOptions) || {};

    document.body.classList.toggle('mobile-hide-week-nav-btns', Boolean(mOpts.hideWeekNavButtons));
    document.body.classList.toggle('mobile-hide-week-nav-entirely', Boolean(mOpts.hideWeekNavEntirely));
    document.body.classList.toggle('mobile-hide-player-search', Boolean(mOpts.hidePlayerSearch));
    document.body.classList.toggle('mobile-hide-weekly-nonleague', Boolean(mOpts.hideNonLeagueToggle));
    document.body.classList.toggle('mobile-hide-lastman-info', Boolean(mOpts.hideLastManInfo));
    document.body.classList.toggle('mobile-hide-lastman-status', Boolean(mOpts.hideLastManStatusDropdown));

    updateMobileControlsBarVisibility();
  }

  /**
   * Auto-hide any .panel-controls-bar container on mobile if none of its controls are visible
   */
  function updateMobileControlsBarVisibility() {
    const isMobile = window.innerWidth <= 768;
    document.querySelectorAll('.panel-controls-bar').forEach(bar => {
      if (!isMobile) {
        bar.classList.remove('is-empty-bar');
        return;
      }
      const children = Array.from(bar.children);
      const hasVisibleChild = children.some(child => {
        const cs = window.getComputedStyle(child);
        if (cs.display === 'none' || cs.visibility === 'hidden') return false;
        // Check if all actionable child controls are hidden
        const controls = child.querySelectorAll('input:not([type="hidden"]), select, button, label, .filter-group, .cup-mode-btn');
        if (controls.length > 0) {
          return Array.from(controls).some(c => {
            const sc = window.getComputedStyle(c);
            return sc.display !== 'none' && sc.visibility !== 'hidden';
          });
        }
        return true;
      });
      bar.classList.toggle('is-empty-bar', !hasVisibleChild);
    });
  }

  /**
   * Dynamically applies tab ordering and visibility rules to desktop navigation buttons
   * and the mobile dropdown selector. Switches to first visible tab if active tab is hidden.
   */
  function applyTabVisibility() {
    const isMobile = window.innerWidth <= 1024;
    const orderedTabs = getOrderedTabs();

    // Apply mobile display options and custom info bar texts
    applyInfoStyles();
    applyMobileUiOptions();
    applyTabSubtitles();

    // 1. Desktop Tab Buttons in .tab-nav (re-ordered dynamically in DOM)
    const tabNav = elements.tabNav || document.querySelector('.tab-nav');
    if (tabNav) {
      orderedTabs.forEach(t => {
        const btn = tabNav.querySelector(`.tab-btn[data-tab="${t.id}"]`);
        if (btn) {
          btn.innerHTML = `${t.icon} ${t.name}`;
          btn.style.display = isTabHiddenOnDesktop(t.id) ? 'none' : '';
          tabNav.appendChild(btn); // Re-orders existing DOM node without losing listeners
        }
      });
    }

    // 2. Mobile Select Dropdown Options (#mobile-tab-select)
    if (elements.mobileTabSelect) {
      const currentSelected = state.activeTab || elements.mobileTabSelect.value;
      elements.mobileTabSelect.innerHTML = '';
      orderedTabs.forEach(t => {
        if (!isTabHiddenOnMobile(t.id) || t.id === currentSelected) {
          const opt = document.createElement('option');
          opt.value = t.id;
          opt.textContent = t.label;
          if (t.id === currentSelected) {
            opt.selected = true;
          }
          elements.mobileTabSelect.appendChild(opt);
        }
      });
    }

    // 3. Ensure the active tab is visible in the current viewport; if hidden and not directly requested, switch to first visible
    const requestedTab = resolveRequestedTabFromUrl();
    const currentTab = state.activeTab;
    const isCurrentHidden = isMobile ? isTabHiddenOnMobile(currentTab) : isTabHiddenOnDesktop(currentTab);
    if ((isCurrentHidden || !currentTab) && currentTab !== requestedTab) {
      const firstVisible = orderedTabs.find(t => isMobile ? !isTabHiddenOnMobile(t.id) : !isTabHiddenOnDesktop(t.id));
      if (firstVisible) {
        activateTab(firstVisible.id);
      }
    }
  }

  /**
   * Event Listeners Setup
   */
  function setupEventListeners() {
    // Tab Switching (Desktop buttons & mobile select)
    elements.tabButtons.forEach(btn => {
      btn.addEventListener('click', () => {
        const targetTab = btn.getAttribute('data-tab');
        activateTab(targetTab);
      });
    });

    if (elements.mobileTabSelect) {
      elements.mobileTabSelect.addEventListener('change', (e) => {
        activateTab(e.target.value);
      });
    }

    // Mobile Touch Swipe Gesture Navigation between visible tabs
    let touchStartX = 0;
    let touchStartY = 0;
    let touchStartTime = 0;
    let touchTarget = null;

    function isInsideHorizontallyScrollable(el, direction) {
      let cur = el;
      while (cur && cur !== document.body && cur !== document.documentElement) {
        if (['INPUT', 'SELECT', 'TEXTAREA'].includes(cur.tagName)) return true;
        if (cur.scrollWidth > cur.clientWidth + 4) {
          const style = window.getComputedStyle(cur);
          const overflowX = style.overflowX;
          if (overflowX === 'auto' || overflowX === 'scroll') {
            // Swiping right (direction > 0): if container is scrolled right, let user scroll container
            if (direction > 0 && cur.scrollLeft > 6) return true;
            // Swiping left (direction < 0): if container has scrollable space to the right, let user scroll container
            if (direction < 0 && cur.scrollLeft < (cur.scrollWidth - cur.clientWidth - 6)) return true;
          }
        }
        cur = cur.parentElement;
      }
      return false;
    }

    document.addEventListener('touchstart', (e) => {
      if (window.innerWidth > 1024) return;
      if (!e.touches || e.touches.length !== 1) return;
      touchStartX = e.touches[0].clientX;
      touchStartY = e.touches[0].clientY;
      touchStartTime = Date.now();
      touchTarget = e.target;
    }, { passive: true });

    document.addEventListener('touchend', (e) => {
      if (window.innerWidth > 1024) return;
      if (!e.changedTouches || e.changedTouches.length !== 1) return;
      const deltaX = e.changedTouches[0].clientX - touchStartX;
      const deltaY = e.changedTouches[0].clientY - touchStartY;
      const deltaTime = Date.now() - touchStartTime;

      // Thresholds: quick horizontal swipe (< 750ms, >= 50px, predominantly horizontal)
      if (deltaTime > 750) return;
      if (Math.abs(deltaX) < 50 || Math.abs(deltaX) < Math.abs(deltaY) * 1.4) return;

      const direction = deltaX > 0 ? 1 : -1; // 1 = swipe right (prev tab), -1 = swipe left (next tab)
      if (touchTarget && touchTarget.closest && (touchTarget.closest('.accordion-detail-row') || touchTarget.closest('.scorecard-accordion-box'))) return;
      if (isInsideHorizontallyScrollable(touchTarget, direction)) return;

      const orderedTabs = getOrderedTabs();
      const visibleTabs = orderedTabs.filter(t => !isTabHiddenOnMobile(t.id));
      if (visibleTabs.length <= 1) return;

      const currIdx = visibleTabs.findIndex(t => t.id === state.activeTab);
      if (currIdx === -1) return;

      if (direction === -1 && currIdx < visibleTabs.length - 1) {
        // Swipe Left: advance to next tab
        activateTab(visibleTabs[currIdx + 1].id);
      } else if (direction === 1 && currIdx > 0) {
        // Swipe Right: go back to previous tab
        activateTab(visibleTabs[currIdx - 1].id);
      }
    }, { passive: true });

    // Dynamic tab visibility responsive resize handler (ignore vertical toolbar resize on mobile scroll)
    let lastWindowWidth = window.innerWidth;
    let resizeTimer = null;
    window.addEventListener('resize', () => {
      if (window.innerWidth === lastWindowWidth) return;
      lastWindowWidth = window.innerWidth;
      clearTimeout(resizeTimer);
      resizeTimer = setTimeout(() => {
        applyTabVisibility();
      }, 100);
    });

    // Winter League table header sorting
    // 1st click: smallest to largest (asc) for 'pos' (winner first) and 'cut' (biggest cuts first)
    // 1st click: largest to smallest (desc) for 'rounds', 'avg', 'money', 'total'
    // 2nd click: reverses direction, subsequent clicks toggle back and forth
    const leaderboardSortThs = document.querySelectorAll('#leaderboard-table th.sortable-th');
    leaderboardSortThs.forEach(th => {
      th.addEventListener('click', () => {
        const col = th.getAttribute('data-sort');
        if (!col) return;
        if (state.leaderboardSortCol === col) {
          state.leaderboardSortDir = state.leaderboardSortDir === 'desc' ? 'asc' : 'desc';
        } else {
          state.leaderboardSortCol = col;
          if (col === 'cut' || col === 'pos') {
            state.leaderboardSortDir = 'asc';
          } else if (col === 'total' || col === 'avg') {
            state.leaderboardSortDir = (state.leaderboardScoreMode === 'gross' || state.leaderboardScoreMode === 'nett') ? 'asc' : 'desc';
          } else {
            state.leaderboardSortDir = 'desc';
          }
        }
        renderLeaderboardView();
      });
    });

    const weeklySortThs = document.querySelectorAll('#weekly-table th.sortable-th');
    weeklySortThs.forEach(th => {
      th.addEventListener('click', () => {
        const col = th.getAttribute('data-sort');
        if (!col) return;
        if (state.weeklySortCol === col) {
          state.weeklySortDir = state.weeklySortDir === 'desc' ? 'asc' : 'desc';
        } else {
          state.weeklySortCol = col;
          if (col === 'pos' || col === 'cut') {
            state.weeklySortDir = 'asc';
          } else if (col === 'total') {
            state.weeklySortDir = (state.weeklyScoreMode === 'gross' || state.weeklyScoreMode === 'nett') ? 'asc' : 'desc';
          } else {
            state.weeklySortDir = 'desc';
          }
        }
        renderWeeklyView();
      });
    });

    // Leaderboard search & week navigation
    if (elements.leaderboardSearch) {
      elements.leaderboardSearch.addEventListener('input', () => {
        renderLeaderboardView();
      });
    }

    if (elements.btnLeaderboardPrev) {
      elements.btnLeaderboardPrev.addEventListener('click', () => {
        const current = state.leaderboardWeek || state.latestWeek;
        if (current > 1) {
          state.leaderboardWeek = current - 1;
          renderLeaderboardView();
        }
      });
    }

    if (elements.btnLeaderboardNext) {
      elements.btnLeaderboardNext.addEventListener('click', () => {
        const current = state.leaderboardWeek || state.latestWeek;
        if (current < state.latestWeek) {
          state.leaderboardWeek = current + 1;
          renderLeaderboardView();
        }
      });
    }

    if (elements.leaderboardWeekSelect) {
      elements.leaderboardWeekSelect.addEventListener('change', (e) => {
        const selected = parseInt(e.target.value, 10);
        if (selected >= 1 && selected <= state.latestWeek) {
          state.leaderboardWeek = selected;
          renderLeaderboardView();
        }
      });
    }

    // Week selector and navigation
    if (elements.btnWeeklyPrev) {
      elements.btnWeeklyPrev.addEventListener('click', () => {
        const current = state.selectedWeek || state.latestWeek;
        if (current > 1) {
          state.selectedWeek = current - 1;
          renderWeeklyView();
        }
      });
    }

    if (elements.btnWeeklyNext) {
      elements.btnWeeklyNext.addEventListener('click', () => {
        const current = state.selectedWeek || state.latestWeek;
        if (current < state.latestWeek) {
          state.selectedWeek = current + 1;
          renderWeeklyView();
        }
      });
    }

    if (elements.weekSelect) {
      elements.weekSelect.addEventListener('change', (e) => {
        state.selectedWeek = parseInt(e.target.value, 10);
        renderWeeklyView();
      });
    }

    // Weekly search & non-league toggle
    if (elements.weeklySearch) {
      elements.weeklySearch.addEventListener('input', () => {
        renderWeeklyView();
      });
    }

    if (elements.weeklyHideNonLeague) {
      elements.weeklyHideNonLeague.addEventListener('click', (e) => {
        e.preventDefault();
        cycleWeeklyLeagueFilter();
      });
    }

    const lblWeeklyLeagueFilter = document.getElementById('lbl-weekly-league-filter');
    if (lblWeeklyLeagueFilter) {
      lblWeeklyLeagueFilter.addEventListener('click', (e) => {
        if (e.target !== elements.weeklyHideNonLeague) {
          e.preventDefault();
          cycleWeeklyLeagueFilter();
        }
      });
    }

    const leaderboardScoreModeChk = document.getElementById('leaderboard-score-mode');
    if (leaderboardScoreModeChk) {
      leaderboardScoreModeChk.addEventListener('click', (e) => {
        e.preventDefault();
        cycleLeaderboardScoreMode();
      });
    }

    const lblLeaderboardScoreMode = document.getElementById('lbl-leaderboard-score-mode');
    if (lblLeaderboardScoreMode) {
      lblLeaderboardScoreMode.addEventListener('click', (e) => {
        if (e.target !== leaderboardScoreModeChk) {
          e.preventDefault();
          cycleLeaderboardScoreMode();
        }
      });
    }

    if (elements.weeklyShowGross) {
      elements.weeklyShowGross.addEventListener('click', (e) => {
        e.preventDefault();
        cycleWeeklyScoreMode();
      });
    }

    const lblWeeklyScoreMode = document.getElementById('lbl-weekly-score-mode');
    if (lblWeeklyScoreMode) {
      lblWeeklyScoreMode.addEventListener('click', (e) => {
        if (e.target !== elements.weeklyShowGross) {
          e.preventDefault();
          cycleWeeklyScoreMode();
        }
      });
    }

    // Eclectic search, filter & week navigation
    if (elements.eclecticSearch) {
      elements.eclecticSearch.addEventListener('input', () => {
        renderEclecticView();
      });
    }

    if (elements.eclecticHideNonLeague) {
      elements.eclecticHideNonLeague.addEventListener('change', () => {
        renderEclecticView();
      });
    }

    if (elements.eclecticScoringMode) {
      elements.eclecticScoringMode.addEventListener('change', (e) => {
        state.eclecticScoringMode = e.target.value;
        state.eclecticSortCol = null;
        state.eclecticSortDir = 'desc';
        renderEclecticView();
      });
    }

    // Eclectic table header sorting
    // 1st click: smallest to largest (asc) for 'pos' (winner first)
    // 1st click: largest to smallest (desc) for 'rounds', 'points', 'nett'
    // Subsequent clicks: reverse direction
    if (elements.eclecticTheadTr) {
      elements.eclecticTheadTr.addEventListener('click', (e) => {
        const th = e.target.closest('th.sortable-th');
        if (!th) return;
        const col = th.getAttribute('data-sort');
        if (!col) return;
        if (state.eclecticSortCol === col) {
          state.eclecticSortDir = state.eclecticSortDir === 'desc' ? 'asc' : 'desc';
        } else {
          state.eclecticSortCol = col;
          // 'pos' sorts low to high (asc) on first click; 'rounds', 'points', 'nett' sort high to low (desc)
          state.eclecticSortDir = (col === 'pos') ? 'asc' : 'desc';
        }
        renderEclecticView();
      });
    }

    if (elements.btnEclecticPrev) {
      elements.btnEclecticPrev.addEventListener('click', () => {
        const current = state.eclecticWeek || state.latestWeek;
        if (current > 1) {
          state.eclecticWeek = current - 1;
          renderEclecticView();
        }
      });
    }
    if (elements.btnEclecticNext) {
      elements.btnEclecticNext.addEventListener('click', () => {
        const current = state.eclecticWeek || state.latestWeek;
        if (current < state.latestWeek) {
          state.eclecticWeek = current + 1;
          renderEclecticView();
        }
      });
    }
    if (elements.eclecticWeekSelect) {
      elements.eclecticWeekSelect.addEventListener('change', (e) => {
        const selected = parseInt(e.target.value, 10);
        if (selected >= 1 && selected <= state.latestWeek) {
          state.eclecticWeek = selected;
          renderEclecticView();
        }
      });
    }

    // Magic 2's search, filter, subview & week navigation
    if (elements.magic2sSearch) {
      elements.magic2sSearch.addEventListener('input', () => {
        renderMagic2sView();
      });
    }

    if (elements.btnMagic2sPrev) {
      elements.btnMagic2sPrev.addEventListener('click', () => {
        const current = state.magic2sWeek || state.latestWeek;
        if (current > 1) {
          state.magic2sWeek = current - 1;
          renderMagic2sView();
        }
      });
    }

    if (elements.btnMagic2sNext) {
      elements.btnMagic2sNext.addEventListener('click', () => {
        const current = state.magic2sWeek || state.latestWeek;
        if (current < state.latestWeek) {
          state.magic2sWeek = current + 1;
          renderMagic2sView();
        }
      });
    }

    if (elements.magic2sWeekSelect) {
      elements.magic2sWeekSelect.addEventListener('change', (e) => {
        const selected = parseInt(e.target.value, 10);
        if (selected >= 1 && selected <= state.latestWeek) {
          state.magic2sWeek = selected;
          renderMagic2sView();
        }
      });
    }


    // Last Man Standing filters and settings
    if (elements.lastmanSearch) {
      elements.lastmanSearch.addEventListener('input', () => {
        renderLastManView();
      });
    }
    if (elements.btnLastmanPrev) {
      elements.btnLastmanPrev.addEventListener('click', () => {
        const current = state.lastmanWeek || state.latestWeek;
        if (current > 1) {
          state.lastmanWeek = current - 1;
          renderLastManView();
        }
      });
    }
    if (elements.btnLastmanNext) {
      elements.btnLastmanNext.addEventListener('click', () => {
        const current = state.lastmanWeek || state.latestWeek;
        if (current < state.latestWeek) {
          state.lastmanWeek = current + 1;
          renderLastManView();
        }
      });
    }
    if (elements.lastmanWeekSelect) {
      elements.lastmanWeekSelect.addEventListener('change', (e) => {
        const selected = parseInt(e.target.value, 10);
        if (selected >= 1 && selected <= state.latestWeek) {
          state.lastmanWeek = selected;
          renderLastManView();
        }
      });
    }
    if (elements.lastmanCfgPoints) {
      elements.lastmanCfgPoints.addEventListener('change', () => {
        renderLastManView();
      });
    }
    if (elements.lastmanCfgOrder) {
      elements.lastmanCfgOrder.addEventListener('change', () => {
        renderLastManView();
      });
    }
    if (elements.lastmanCfgEligibility) {
      elements.lastmanCfgEligibility.addEventListener('change', () => {
        renderLastManView();
      });
    }
    if (elements.lastmanCfgLives) {
      elements.lastmanCfgLives.addEventListener('change', () => {
        renderLastManView();
      });
    }
    if (elements.lastmanCfgHideUnplayed) {
      elements.lastmanCfgHideUnplayed.addEventListener('change', () => {
        renderLastManView();
      });
    }
    if (elements.btnResetLastmanCfg) {
      elements.btnResetLastmanCfg.addEventListener('click', () => {
        syncLastManSettingsControls();
        renderLastManView();
      });
    }

    // Bingo Mode toggle (Gross Pars vs Net Birdies)
    if (elements.btnBingoModeGross) {
      elements.btnBingoModeGross.addEventListener('click', () => {
        if (state.bingoMode !== 'gross') {
          state.bingoMode = 'gross';
          renderParBingoView();
        }
      });
    }

    if (elements.btnBingoModeNett) {
      elements.btnBingoModeNett.addEventListener('click', () => {
        if (state.bingoMode !== 'nett') {
          state.bingoMode = 'nett';
          renderParBingoView();
        }
      });
    }

    // Bingo filters, search & week navigation
    if (elements.btnParbingoPrev) {
      elements.btnParbingoPrev.addEventListener('click', () => {
        const current = state.parbingoWeek || state.latestWeek;
        if (current > 1) {
          state.parbingoWeek = current - 1;
          renderParBingoView();
        }
      });
    }

    if (elements.btnParbingoNext) {
      elements.btnParbingoNext.addEventListener('click', () => {
        const current = state.parbingoWeek || state.latestWeek;
        if (current < state.latestWeek) {
          state.parbingoWeek = current + 1;
          renderParBingoView();
        }
      });
    }

    if (elements.parbingoWeekSelect) {
      elements.parbingoWeekSelect.addEventListener('change', (e) => {
        const selected = parseInt(e.target.value, 10);
        if (selected >= 1 && selected <= state.latestWeek) {
          state.parbingoWeek = selected;
          renderParBingoView();
        }
      });
    }

    if (elements.parbingoFilterEligibility) {
      elements.parbingoFilterEligibility.addEventListener('change', (e) => {
        state.parbingoEligibility = e.target.value;
        renderParBingoView();
      });
    }

    if (elements.parbingoSearch) {
      elements.parbingoSearch.addEventListener('input', () => {
        renderParBingoView();
      });
    }

    // Dismiss local notice banner
    if (elements.localNoticeClose && elements.localProtocolBanner) {
      elements.localNoticeClose.addEventListener('click', () => {
        elements.localProtocolBanner.style.display = 'none';
      });
    }

    // Winter League Cup controls (/cup)
    if (elements.btnCupModeTable) {
      elements.btnCupModeTable.addEventListener('click', () => {
        if (state.cupSubView !== 'table') {
          state.cupSubView = 'table';
          renderCupView();
        }
      });
    }

    if (elements.btnCupModeFixtures) {
      elements.btnCupModeFixtures.addEventListener('click', () => {
        if (state.cupSubView !== 'fixtures') {
          state.cupSubView = 'fixtures';
          renderCupView();
        }
      });
    }

    if (elements.btnCupModePots) {
      elements.btnCupModePots.addEventListener('click', () => {
        if (state.cupSubView !== 'pots') {
          state.cupSubView = 'pots';
          renderCupView();
        }
      });
    }

    if (elements.btnCupModeBracket) {
      elements.btnCupModeBracket.addEventListener('click', () => {
        if (state.cupSubView !== 'bracket') {
          state.cupSubView = 'bracket';
          renderCupView();
        }
      });
    }

    const getCupWeekBounds = () => {
      const cfg = state.cupConfig || DEFAULT_CUP_CONFIG;
      const startWeek = (typeof cfg.startWeek === 'number' && cfg.startWeek >= 1) ? cfg.startWeek : 1;
      const groupWeeks = cfg.groupWeeks || 10;
      return { startWeek, endWeek: startWeek + groupWeeks - 1 };
    };

    const setCupFixturesWeek = (nextWeek) => {
      const { startWeek, endWeek } = getCupWeekBounds();
      if (nextWeek >= startWeek && nextWeek <= endWeek) {
        state.cupWeek = nextWeek;
        renderCupFixtures();
      }
    };

    [elements.btnCupPrev, elements.btnCupDesktopPrev].filter(Boolean).forEach(btn => {
      btn.addEventListener('click', () => setCupFixturesWeek(state.cupWeek - 1));
    });

    [elements.btnCupNext, elements.btnCupDesktopNext].filter(Boolean).forEach(btn => {
      btn.addEventListener('click', () => setCupFixturesWeek(state.cupWeek + 1));
    });

    [elements.cupWeekSelect, elements.cupDesktopWeekSelect].filter(Boolean).forEach(sel => {
      sel.addEventListener('change', (e) => {
        setCupFixturesWeek(parseInt(e.target.value, 10));
      });
    });

    [elements.cupPotSelect].filter(Boolean).forEach(sel => {
      sel.addEventListener('change', (e) => {
        state.cupPotFilter = e.target.value;
        renderCupFixtures();
      });
    });

    if (elements.cupBracketRoundSelect) {
      elements.cupBracketRoundSelect.addEventListener('change', (e) => {
        setCupBracketRound(e.target.value);
      });
    }

    if (elements.btnCupBracketPrev) {
      elements.btnCupBracketPrev.addEventListener('click', () => {
        cycleCupBracketRound(-1);
      });
    }

    if (elements.btnCupBracketNext) {
      elements.btnCupBracketNext.addEventListener('click', () => {
        cycleCupBracketRound(1);
      });
    }

    if (elements.cupSearch) {
      elements.cupSearch.addEventListener('input', () => {
        if (state.cupSubView === 'table') {
          renderCupStandings();
          renderCupFixtures();
        } else if (state.cupSubView === 'fixtures') {
          renderCupFixtures();
        }
      });
    }

    // Course Statistics round filter
    if (elements.statsRoundFilter) {
      elements.statsRoundFilter.addEventListener('change', () => {
        renderStatsView();
      });
    }

    // Course Statistics table header sorting
    const statsTable = document.getElementById('stats-table');
    if (statsTable) {
      const statsThead = statsTable.querySelector('thead');
      if (statsThead) {
        statsThead.addEventListener('click', (e) => {
          const th = e.target.closest('th.sortable-th');
          if (!th) return;
          const col = th.getAttribute('data-sort');
          if (!col) return;
          if (state.statsSortCol === col) {
            state.statsSortDir = state.statsSortDir === 'asc' ? 'desc' : 'asc';
          } else {
            state.statsSortCol = col;
            // Naturally ascending for hole, name, par, si, diff, rank; descending for avg, scores, birdies, pars, bogeys, doubles
            if (['hole', 'name', 'par', 'si', 'rank'].includes(col)) {
              state.statsSortDir = 'asc';
            } else {
              state.statsSortDir = 'desc';
            }
          }
          renderStatsView();
        });
      }
    }

    // Fixtures season toggle button
    if (elements.btnFixturesSeasonToggle) {
      elements.btnFixturesSeasonToggle.addEventListener('click', () => {
        const nextSeason = state.fixturesSeason === 'winter' ? 'summer' : 'winter';
        state.fixturesSeason = nextSeason;
        if (nextSeason === 'summer') {
          state.fixturesDayFilter = 'Saturday';
        }
        renderFixturesView();
      });
    }

    // Fixtures status toggle button (FUTURE ↔ COMPLETED)
    if (elements.btnFixturesStatusToggle) {
      elements.btnFixturesStatusToggle.addEventListener('click', () => {
        state.fixturesFilter = (state.fixturesFilter === 'completed') ? 'upcoming' : 'completed';
        renderFixturesView();
      });
    }

    // Fixtures day cycle button (SATURDAY ➔ WEDNESDAY ➔ OTHER ➔ ALL DAYS)
    if (elements.btnFixturesDayToggle) {
      elements.btnFixturesDayToggle.addEventListener('click', () => {
        if ((state.fixturesSeason || 'winter') === 'winter') return;
        const cycle = ['Saturday', 'Wednesday', 'other', 'all'];
        const currentIdx = cycle.indexOf(state.fixturesDayFilter);
        const nextIdx = (currentIdx === -1) ? 0 : (currentIdx + 1) % cycle.length;
        state.fixturesDayFilter = cycle[nextIdx];
        renderFixturesView();
      });
    }

    // Fixtures search input
    if (elements.fixturesSearch) {
      elements.fixturesSearch.addEventListener('input', () => {
        renderFixturesView();
      });
    }

    // Fixtures table row / button clicks (delegated)
    if (elements.fixturesTbody) {
      elements.fixturesTbody.addEventListener('click', (e) => {
        const cupTag = e.target.closest('.fixture-cup-tag');
        if (cupTag) {
          e.stopPropagation();
          const cupW = parseInt(cupTag.getAttribute('data-cup-week'), 10);
          if (cupW && elements.cupWeekSelect) {
            elements.cupWeekSelect.value = String(cupW);
            state.cupWeek = cupW;
          }
          activateTab('tab-cup');
          return;
        }
        const row = e.target.closest('tr[data-clickable="true"]');
        if (!row) return;
        const week = parseInt(row.getAttribute('data-week'), 10);
        if (week && !isNaN(week)) {
          state.selectedWeek = week;
          if (elements.weeklyWeekSelect) elements.weeklyWeekSelect.value = week;
          activateTab('tab-weekly');
        }
      });
    }

    // Universal hash change routing (e.g. #cup, #eclectic, #bingo, #magic2s, #lastman, #player, #league, #weekly, #stats, #fixtures)
    window.addEventListener('hashchange', () => {
      const target = resolveRequestedTabFromUrl();
      if (target) {
        activateTab(target);
        applyTabVisibility();
      }
    });
  }

  // Initial Boot
  document.addEventListener('DOMContentLoaded', () => {
    // Show initial active tab (honoring URL request if present)
    const initialTarget = resolveRequestedTabFromUrl() || state.activeTab;
    activateTab(initialTarget);

    setupEventListeners();
    loadData();
  });

})();

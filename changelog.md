# Changelog

All notable changes to the Port Glasgow Golf Club (PGGC) Winter Season Results Web App are documented in this file.

## [2026-12-28]
### Added & Improved
- **3-Day / Monday Rollover Support (`day c` / `Monday`)**:
  - Updated `admin/process_raw.js`, `admin/process_raw.php`, and `admin/process_raw.py` so `{week}c.csv` / `{week}c_raw.csv` files are recognized, merged alongside `a` (Saturday) and `b` (Sunday), and tagged with `"day": "Monday"`.
  - Updated `detectTargetFilename()` in `admin/sync_scottishgolf.js` to map Monday (`getDay() === 1`) to suffix `c` and automatically fall back to the weekend fixture that ended the previous day (Sunday) when auto-detecting the week number from `config/fixtures.json`.
  - Added `.sc-pill-day.day-mon` styling in `style.css` and `Monday` badge class detection in `app.js` for the scorecard drawer.

## [2026-12-13]
### Fixed & Improved
- **Scottish Golf Auto-Sync Calendar Fallback (`admin/sync_scottishgolf.js`)**:
  - Added `lookupCompetitionIdFromCalendar()` and `saveCompetitionIdToConfig()` so when `admin/scottishgolf_comps.json` has an entry with an empty `competitionId` (such as Week 7 on `2026-12-12` / `2026-12-13`), `sync_scottishgolf.js` automatically queries the Scottish Golf calendar for that date, saves the discovered `competitionId`, and proceeds with the sync (supporting multi-day start/end ranges, any `Competition` URL variant, and surfacing expired-cookie errors).
  - Improved the error message to distinguish between a missing date entry and an entry with an empty `competitionId`.

## [2026-11-29]
### Fixed
- **Admin Save Error (`admin/admin.html`)**:
  - Fixed `ReferenceError: key is not defined` in `saveConfigurations()` where `else if (key === 'bonus')` referenced `key` instead of the loop variable `cat` (`if (cat === 'bonus')`), which broke saving `cuts.json` (including ad-hoc cut edits) and other non-competition configs.

## [2026-11-22]
### Fixed & Improved
- **Winter Cup Default Round & Round Labels (`app.js`)**:
  - Added `resolveDefaultCupWeek()` and called it in both `loadData()` and `loadDataset()` so the Cup view defaults to the current active round (`state.latestWeek` clamped to the Cup group stage) instead of always defaulting to Week 3 in HTTP mode.
  - Updated `populateCupWeekSelector()` to display Cup rounds as `Round 1 (Week 3)`, `Round 2 (Week 4)`, etc.

## [2026-11-21]
### Added
- **Weekly Bonus Points System (`config/bonus.json`, `app.js`, `index.html`, `style.css`, `admin/`)**:
  - Created `config/bonus.json` with Week 4 configured for **Double Points on Magic 2's Holes** (`double_magic2s`, reading that week's 3 drawn Par 3 holes from `config/magic2s.json`). Supports `double_magic2s`, `double_par3`, `double_par4`, `double_par5`, `double_holes`, and `flat_per_round` rules.
  - Updated `processCompetitionEngine()` and `assignWeeklyRanks()` in `app.js` so handicap cuts are always calculated from the base 18-hole Stableford score (`stablefordTotal`), and bonus points are added afterward to **Weekend Stableford** and **Winter League** only (leaving Eclectic, Magic 2's, Last Man Standing, Bingo, Winter Cup, and Course Stats unchanged).
  - Updated `#weekly-table` in `index.html`, `app.js`, and `style.css` to display `PTS` (base Stableford), `BNS` (bonus points), and `TOT` (`PTS + BNS`), with responsive mobile columns shown automatically on weeks with active bonus rules.
  - Added bonus indicators in the Weekend Stableford scorecard drawer, Winter League 1–10 chip tooltips, and player rounds breakdown.
  - Registered `bonus.json` in `admin/api.php`, `admin/admin_server.js`, and `admin/process_raw.js`, and added a **Bonus Points Rules** editor in `admin/admin.html` under **Competitions**.

## [2026-11-17]
### Added
- **Handicap Allowance Comparison Portal (`allowances/`)**:
  - Created an isolated portal under `allowances/` (`allowances/index.html`, `allowances/app.js`, `allowances/style.css`) that displays **Weekend Stableford** and **Winter League** results without modifying the main site.
  - Added `◀` / `▶` allowance navigation controls (`100% / 1.00`, `95% / 0.95`, `90% / 0.9`, `85% / 0.85`) positioned next to the week buttons on desktop and stacked above the week buttons on mobile.
  - Replaced previous-week rank arrows with position-difference arrows (`▲N` / `▼N`) comparing each player's rank at the active allowance against their baseline rank at `allowance = 1` (100%).
  - Aligned `allowances/app.js` with `app.js` for ad-hoc cut scheduling (`startWeek` / `durationWeeks` / `endWeek` and next-week delta in `getWeeklyCutDetails`), 4/5-point Stableford & gross score chip classes (`pt-4`, `pt-5`, `gross-chip`), and player HCI display format (`8.4 (8)`).
  - Replaced the `CUT` column in both **Stableford** and **League** views of `allowances/` with a sortable `DIFF` column showing each player's points difference compared to `allowance = 1` (100%), while keeping the position-difference arrows (`▲N` / `▼N`) beside each player's name when viewing reduced allowances.
  - Ordered `TOT` before `DIFF` on both **Stableford** and **League** tables and added responsive mobile column widths (`13% / 57% / 15% / 15%`) in `allowances/style.css` so `DIFF` renders cleanly on mobile.
  - Restored League 1–10 score heatmap chip styling in `allowances/app.js` (`score-hm-40` through `score-hm-low` / `score-empty` matching `app.js`).

### Fixed
- **Admin Portal Path Portability (`admin/.htaccess`, `admin/admin.html`, `admin/admin_server.js`)**:
  - Removed the hardcoded `RewriteBase /pggcwl/admin/` from `admin/.htaccess` so Apache `api/*` rewrites resolve relative to whichever directory the project is hosted in (e.g., `/wl/admin/`).
  - Fixed `apiFetch()` in `admin/admin.html` so its `api.php?endpoint=` fallback converts the first `?` in an endpoint's query string to `&` (preventing malformed URLs like `api.php?endpoint=members?v=...` when `mod_rewrite` is unavailable).
  - Updated `admin/admin_server.js` to strip any leading folder prefix before `/admin/api/` dynamically rather than hardcoding `/pggcwl/admin/api/`.
### Documentation
- Updated `readme.md` to reflect the `wl/` project directory and path-agnostic admin routing.
- Created `changelog.md` to track ongoing changes.

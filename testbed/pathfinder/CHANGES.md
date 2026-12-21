# What was changed from PathFinder

The original is [Ep1cGaimer/PathFinder](https://github.com/Ep1cGaimer/PathFinder) at commit
`91f6ff3dcc9b241baee73a424f387ff3fd6a76e4`. It was only read, never changed. This copy has no database, no API, no key
and no network access. All data comes from `data/make_data.py`: random walks on an invented grid.

## PathFinder's own functions

| Here | From | Edits |
| --- | --- | --- |
| `distance_meters`, `route_pieces`, `quality_band`, `merge_segments` | `backend/app/services/routing.py` | leading `_` dropped; `dict` type hints made exact (`Piece`, `Merged`, `ScoreRow`); `target_meters` has no default |
| `summarize_quality` | the middle of `_score_candidate`, same file | the lines that work out coverage and quality, as a function of their own, returning a small record. The database calls around them are gone. The original returns early when there are no pieces; here that case divides by zero, as those lines alone would |
| `route_chunks` | `backend/app/seed.py` | exact type hints; `edges_per_chunk` has no default |
| `percentile`, `latency_summary` | `backend/scripts/benchmark_geospatial.py` | `latency_summary` wraps the script's two calls, for the 95th and 99th percentile |
| `feature` | `mobile/components/MapCanvas.maplibre.tsx` | formatting |
| `nearbyFeatures`, `routeFeatures`, `selectedBounds` | the bodies of `useMemo` and `useEffect` in the same file | plain functions instead of React hooks; the stand-in segment has all its fields instead of a cast; `quality_segments` is always present, so `?.` became `.`; the features are returned without their collection wrapper |
| `qualityColor`, the types | `mobile/src/theme.ts`, `mobile/src/types.ts` | only the parts that are used |

The logic of every one is as it was, line for line apart from the edits above.

## Added, not PathFinder code

`backend/offline_db.py` has `score_by_proximity`, `score_by_road` and `match_roads`. PathFinder does this work in PostGIS.
These follow its SQL step by step in Python, so there is something slow to test on. **A speedup here says nothing about
PathFinder's real queries**, which use database indexes. A road or a piece is reduced to its centre point, and distance
is PathFinder's own planar formula instead of PostGIS geography distance.

## What this test bed can't show

PathFinder's heavy work happens in the database. Its own Python and TypeScript is short and mostly linear, so its
functions leave room for better constants, not for better algorithms. Few functions suit this kind of tool.

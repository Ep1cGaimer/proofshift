| Batch | Arm | Kept | Same | Wrong | Exotic only | Middle speedup | Rewrites tried | Proofs tried | Model tokens |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| careful-1 | without proof | 11 of 11 | 11 | 0 | 0 | 2.15x | 12 | 0 | 193,583 |
| careful-2 | without proof | 11 of 11 | 10 | 1 | 0 | 2.02x | 11 | 0 | 211,717 |
| plain-1 | without proof | 11 of 11 | 7 | 1 | 3 | 2.67x | 11 | 0 | 200,159 |
| plain-2 | without proof | 11 of 11 | 9 | 0 | 2 | 2.58x | 11 | 0 | 196,531 |
| **all** | **without proof** | **44 of 44** | **37** | **2** | **5** | **2.17x** | **45** | **0** | **801,990** |
| careful-1 | with proof | 10 of 11 | 10 | 0 | 0 | 1.71x | 25 | 16 | 683,199 |
| careful-2 | with proof | 10 of 11 | 10 | 0 | 0 | 1.81x | 25 | 14 | 736,804 |
| plain-1 | with proof | 10 of 11 | 10 | 0 | 0 | 1.71x | 26 | 17 | 703,275 |
| plain-2 | with proof | 10 of 11 | 10 | 0 | 0 | 1.54x | 27 | 12 | 685,231 |
| **all** | **with proof** | **40 of 44** | **40** | **0** | **0** | **1.65x** | **103** | **59** | **2,808,509** |

| Function | Whose | Without proof | With proof | Kept with proof | Proofs tried |
| --- | --- | --- | --- | --- | --- |
| `latency_summary` | PathFinder | 2.04x, 2.02x, 1.90x, 1.98x | 2.04x, 2.02x, 2.02x, 1.70x | 4 of 4 | 1, 1, 1, 1 |
| `merge_segments` | PathFinder | 1.42x, 1.46x (wrong), 1.54x (exotic), 1.68x | none, none, none, none | 0 of 4 | 0, 0, 0, 0 |
| `nearbyFeatures` | PathFinder | 2.26x, 2.01x, 2.67x, 2.58x | 1.46x, 1.60x, 1.39x, 1.35x | 4 of 4 | 3, 2, 1, 1 |
| `routeFeatures` | PathFinder | 2.58x, 2.66x, 3.27x, 3.24x | 1.96x, 2.07x, 2.10x, 2.05x | 4 of 4 | 1, 2, 1, 1 |
| `route_chunks` | PathFinder | 1.30x, 1.55x, 2.17x (wrong), 1.60x | 1.18x, 1.14x, 1.11x, 1.11x | 4 of 4 | 1, 2, 1, 1 |
| `route_pieces` | PathFinder | 1.18x, 1.57x, 1.91x, 1.80x | 1.15x, 1.16x, 1.14x, 1.15x | 4 of 4 | 1, 1, 1, 1 |
| `selectedBounds` | PathFinder | 2.66x, 2.71x, 4.73x, 5.93x | 2.66x, 2.71x, 2.35x, 2.84x | 4 of 4 | 2, 1, 1, 1 |
| `summarize_quality` | PathFinder | 1.21x, 1.27x, 1.29x, 1.20x | 1.21x, 1.17x, 1.29x, 1.37x | 4 of 4 | 1, 2, 7, 1 |
| `match_roads` | added | 3.43x, 3.23x, 10.67x (exotic), 4.05x (exotic) | 2.25x, 2.29x, 2.24x, 2.20x | 4 of 4 | 1, 1, 1, 1 |
| `score_by_proximity` | added | 2.15x, 2.06x, 5.50x (exotic), 3.55x (exotic) | 1.31x, 1.39x, 1.35x, 1.35x | 4 of 4 | 1, 1, 1, 1 |
| `score_by_road` | added | 18.99x, 17.63x, 18.59x, 18.49x | 18.99x, 17.63x, 17.72x, 15.78x | 4 of 4 | 4, 1, 2, 3 |

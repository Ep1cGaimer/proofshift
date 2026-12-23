// No rewrite can guarantee all the requested improvements.
// Replacing map with a loop can change sparse-array behavior, array species,
// overridden map methods, and errors. Even for ordinary dense arrays,
// faster execution on every input requires measurement, not a guarantee.
// The original already performs one pass without an intermediate list.
export function nearbyFeatures(nearbySegments: RoadQualitySegment[]): LineFeature[] {
  return nearbySegments.map((segment) => feature(segment));
}

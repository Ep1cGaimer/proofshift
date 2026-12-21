function swappedPositions(encoded: string): Position[] {
  // decode returns a new array of new pairs on every call, so the pairs can be swapped in place.
  const points = polyline.decode(encoded) as Position[];
  for (let index = 0; index < points.length; index++) {
    const point = points[index];
    const latitude = point[0];
    point[0] = point[1];
    point[1] = latitude;
  }
  return points;
}

export function nearbyFeatures(nearbySegments: RoadQualitySegment[]): LineFeature[] {
  return nearbySegments.map((segment) => ({
    type: "Feature",
    properties: { color: qualityColor(segment.road_quality), routeId: undefined, width: undefined },
    geometry: { type: "LineString", coordinates: swappedPositions(segment.encoded_polyline) },
  }));
}

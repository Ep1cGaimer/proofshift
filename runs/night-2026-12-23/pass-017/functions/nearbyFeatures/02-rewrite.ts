export function nearbyFeatures(nearbySegments: RoadQualitySegment[]): LineFeature[] {
  return nearbySegments.map((segment) => ({
    type: "Feature",
    properties: {
      color: qualityColor(segment.road_quality),
      routeId: undefined,
      width: undefined,
    },
    geometry: {
      type: "LineString",
      coordinates: nearbyCoordinates(segment.encoded_polyline),
    },
  }));
}

function nearbyCoordinates(encoded: string): Position[] {
  const points = polyline.decode(encoded) as Position[];
  for (let i = 0; i < points.length; i++) {
    const point = points[i];
    const latitude = point[0];
    point[0] = point[1];
    point[1] = latitude;
  }
  return points;
}

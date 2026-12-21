export function nearbyFeatures(nearbySegments: RoadQualitySegment[]): LineFeature[] {
  return nearbySegments.map((segment) => ({
    type: "Feature",
    properties: { color: qualityColor(segment.road_quality), routeId: undefined, width: undefined },
    geometry: {
      type: "LineString",
      coordinates: polyline.decode(segment.encoded_polyline).map((point): Position => [point[1], point[0]]),
    },
  }));
}

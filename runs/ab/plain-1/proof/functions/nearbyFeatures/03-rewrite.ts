export function nearbyFeatures(nearbySegments: RoadQualitySegment[]): LineFeature[] {
  const features: LineFeature[] = [];
  for (const segment of nearbySegments) {
    const coordinates: Position[] = [];
    for (const point of polyline.decode(segment.encoded_polyline)) {
      coordinates.push([point[1], point[0]]);
    }
    features.push({
      type: "Feature",
      properties: { color: qualityColor(segment.road_quality), routeId: undefined, width: undefined },
      geometry: { type: "LineString", coordinates: coordinates },
    });
  }
  return features;
}

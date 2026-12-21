export function nearbyFeatures(nearbySegments: RoadQualitySegment[]): LineFeature[] {
  const features: LineFeature[] = [];
  for (let i = 0; i < nearbySegments.length; i++) {
    const segment = nearbySegments[i];
    const color = qualityColor(segment.road_quality);
    const points = polyline.decode(segment.encoded_polyline);
    const coordinates: Position[] = [];
    for (let j = 0; j < points.length; j++) {
      const point = points[j];
      coordinates.push([point[1], point[0]]);
    }
    features.push({
      type: "Feature",
      properties: { color, routeId: undefined, width: undefined },
      geometry: { type: "LineString", coordinates },
    });
  }
  return features;
}

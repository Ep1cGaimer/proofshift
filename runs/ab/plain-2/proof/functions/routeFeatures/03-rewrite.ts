export function routeFeatures(routes: RouteOption[], selectedId: string | undefined): LineFeature[] {
  const features: LineFeature[] = [];
  for (const route of routes) {
    const routeId = route.id;
    const active = routeId === selectedId;
    const segments: RoadQualitySegment[] = route.quality_segments.length
      ? route.quality_segments
      : [{ encoded_polyline: route.encoded_polyline, road_quality: null, observation_count: 0, confidence: 0, status: "unknown" }];
    for (const segment of segments) {
      features.push({
        type: "Feature",
        properties: { color: qualityColor(segment.road_quality), routeId, width: active ? 7 : 4 },
        geometry: {
          type: "LineString",
          coordinates: polyline.decode(segment.encoded_polyline).map((point) => [point[1], point[0]]),
        },
      });
    }
  }
  return features;
}

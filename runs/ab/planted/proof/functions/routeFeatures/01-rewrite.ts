export function routeFeatures(routes: RouteOption[], selectedId: string | undefined): LineFeature[] {
  const features: LineFeature[] = [];
  const seen = new Map<string, LineFeature>();
  for (const route of routes) {
    const width = route.id === selectedId ? 7 : 4;
    const segments: RoadQualitySegment[] = route.quality_segments.length
      ? route.quality_segments
      : [{ encoded_polyline: route.encoded_polyline, road_quality: null, observation_count: 0, confidence: 0, status: "unknown" }];
    for (const segment of segments) {
      const known = seen.get(segment.encoded_polyline);
      if (known) {
        features.push({ type: known.type, properties: { color: known.properties.color, routeId: route.id, width }, geometry: known.geometry });
      } else {
        const made = feature(segment, route.id, width);
        seen.set(segment.encoded_polyline, made);
        features.push(made);
      }
    }
  }
  return features;
}

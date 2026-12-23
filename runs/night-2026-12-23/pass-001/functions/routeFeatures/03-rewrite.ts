export function routeFeatures(routes: RouteOption[], selectedId: string | undefined): LineFeature[] {
  return routes.flatMap((route) => {
    const width = route.id === selectedId ? 7 : 4;
    const segments: RoadQualitySegment[] = route.quality_segments.length
      ? route.quality_segments
      : [{ encoded_polyline: route.encoded_polyline, road_quality: null, observation_count: 0, confidence: 0, status: "unknown" }];
    return segments.map((segment) => feature(segment, route.id, width));
  });
}

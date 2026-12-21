function swappedFeature(segment: RoadQualitySegment, routeId?: string, width?: number): LineFeature {
  return {
    type: "Feature",
    properties: { color: qualityColor(segment.road_quality), routeId, width },
    geometry: {
      type: "LineString",
      coordinates: polyline.decode(segment.encoded_polyline).map((point) => [point[1], point[0]]),
    },
  };
}

export function routeFeatures(routes: RouteOption[], selectedId: string | undefined): LineFeature[] {
  return routes.flatMap((route) => {
    const active = route.id === selectedId;
    const segments: RoadQualitySegment[] = route.quality_segments.length
      ? route.quality_segments
      : [{ encoded_polyline: route.encoded_polyline, road_quality: null, observation_count: 0, confidence: 0, status: "unknown" }];
    return segments.map((segment) => swappedFeature(segment, route.id, active ? 7 : 4));
  });
}

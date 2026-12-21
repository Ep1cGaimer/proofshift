function swappedPositions(encoded: string): Position[] {
  return polyline.decode(encoded).map((point) => [point[1], point[0]]);
}

export function routeFeatures(routes: RouteOption[], selectedId: string | undefined): LineFeature[] {
  const features: LineFeature[] = [];
  for (const route of routes) {
    const routeId = route.id;
    const active = routeId === selectedId;
    if (route.quality_segments.length) {
      for (const segment of route.quality_segments) {
        features.push({
          type: "Feature",
          properties: { color: qualityColor(segment.road_quality), routeId, width: active ? 7 : 4 },
          geometry: { type: "LineString", coordinates: swappedPositions(segment.encoded_polyline) },
        });
      }
    } else {
      features.push({
        type: "Feature",
        properties: { color: qualityColor(null), routeId, width: active ? 7 : 4 },
        geometry: { type: "LineString", coordinates: swappedPositions(route.encoded_polyline) },
      });
    }
  }
  return features;
}

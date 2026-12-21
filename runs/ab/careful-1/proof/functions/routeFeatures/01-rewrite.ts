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

export function routeFeatures(routes: RouteOption[], selectedId: string | undefined): LineFeature[] {
  const features: LineFeature[] = [];
  for (const route of routes) {
    const routeId = route.id;
    const width = routeId === selectedId ? 7 : 4;
    if (route.quality_segments.length) {
      for (const segment of route.quality_segments) {
        features.push({
          type: "Feature",
          properties: { color: qualityColor(segment.road_quality), routeId, width },
          geometry: { type: "LineString", coordinates: swappedPositions(segment.encoded_polyline) },
        });
      }
    } else {
      features.push({
        type: "Feature",
        properties: { color: qualityColor(null), routeId, width },
        geometry: { type: "LineString", coordinates: swappedPositions(route.encoded_polyline) },
      });
    }
  }
  return features;
}

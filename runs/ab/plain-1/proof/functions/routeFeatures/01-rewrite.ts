function decodeSwapped(text: string): Position[] {
  const coordinates: Position[] = [];
  const size = text.length;
  let index = 0;
  let lat = 0;
  let lng = 0;
  let byte = 0;
  let result = 0;
  let shift = 0;
  while (index < size) {
    byte = text.charCodeAt(index++) - 63;
    result = byte & 0x1f;
    shift = 5;
    while (byte >= 0x20) {
      byte = text.charCodeAt(index++) - 63;
      if (shift > 25) return polyline.decode(text).map(([y, x]) => [x, y]);
      result |= (byte & 0x1f) << shift;
      shift += 5;
    }
    lat += result & 1 ? ~(result >> 1) : result >> 1;
    byte = text.charCodeAt(index++) - 63;
    result = byte & 0x1f;
    shift = 5;
    while (byte >= 0x20) {
      byte = text.charCodeAt(index++) - 63;
      if (shift > 25) return polyline.decode(text).map(([y, x]) => [x, y]);
      result |= (byte & 0x1f) << shift;
      shift += 5;
    }
    lng += result & 1 ? ~(result >> 1) : result >> 1;
    coordinates.push([lng / 100000, lat / 100000]);
  }
  return coordinates;
}

export function routeFeatures(routes: RouteOption[], selectedId: string | undefined): LineFeature[] {
  const features: LineFeature[] = [];
  for (const route of routes) {
    const routeId = route.id;
    const width = routeId === selectedId ? 7 : 4;
    const segments = route.quality_segments;
    if (segments.length) {
      for (const segment of segments) {
        features.push({
          type: "Feature",
          properties: { color: qualityColor(segment.road_quality), routeId, width },
          geometry: { type: "LineString", coordinates: decodeSwapped(segment.encoded_polyline) },
        });
      }
    } else {
      features.push({
        type: "Feature",
        properties: { color: qualityColor(null), routeId, width },
        geometry: { type: "LineString", coordinates: decodeSwapped(route.encoded_polyline) },
      });
    }
  }
  return features;
}

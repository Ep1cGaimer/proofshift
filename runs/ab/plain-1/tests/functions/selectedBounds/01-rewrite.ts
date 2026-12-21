function boundsOf(points: number[][]): Bounds {
  const lngs = points.map(([, lng]) => lng);
  const lats = points.map(([lat]) => lat);
  return [Math.min(...lngs), Math.min(...lats), Math.max(...lngs), Math.max(...lats)];
}

export function selectedBounds(encoded: string): Bounds {
  const text = encoded;
  if (!text.length) return [Infinity, Infinity, -Infinity, -Infinity];
  const size = text.length;
  let index = 0;
  let lat = 0;
  let lng = 0;
  let byte = 0;
  let result = 0;
  let shift = 0;
  let minLat = Infinity;
  let minLng = Infinity;
  let maxLat = -Infinity;
  let maxLng = -Infinity;
  while (index < size) {
    byte = text.charCodeAt(index++) - 63;
    result = byte & 0x1f;
    shift = 5;
    while (byte >= 0x20) {
      byte = text.charCodeAt(index++) - 63;
      if (shift > 25) return boundsOf(polyline.decode(text));
      result |= (byte & 0x1f) << shift;
      shift += 5;
    }
    lat += result & 1 ? ~(result >> 1) : result >> 1;
    byte = text.charCodeAt(index++) - 63;
    result = byte & 0x1f;
    shift = 5;
    while (byte >= 0x20) {
      byte = text.charCodeAt(index++) - 63;
      if (shift > 25) return boundsOf(polyline.decode(text));
      result |= (byte & 0x1f) << shift;
      shift += 5;
    }
    lng += result & 1 ? ~(result >> 1) : result >> 1;
    if (lat < minLat) minLat = lat;
    if (lat > maxLat) maxLat = lat;
    if (lng < minLng) minLng = lng;
    if (lng > maxLng) maxLng = lng;
  }
  return [minLng / 100000, minLat / 100000, maxLng / 100000, maxLat / 100000];
}

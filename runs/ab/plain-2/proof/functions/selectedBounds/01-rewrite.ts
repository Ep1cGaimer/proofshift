export function selectedBounds(encoded: string): Bounds {
  const length = encoded.length;
  if (length === 0) return [Infinity, Infinity, -Infinity, -Infinity];
  let index = 0;
  let lat = 0;
  let lng = 0;
  let minLat = Infinity;
  let minLng = Infinity;
  let maxLat = -Infinity;
  let maxLng = -Infinity;
  while (index < length) {
    let byte = 0;
    let shift = 1;
    let result = 0;
    do {
      byte = encoded.charCodeAt(index++) - 63;
      result += (byte & 0x1f) * shift;
      shift *= 32;
    } while (byte >= 0x20);
    if (result < 0x40000000) lat += result & 1 ? ~(result >> 1) : result >> 1;
    else lat += result & 1 ? (-result - 1) / 2 : result / 2;
    shift = 1;
    result = 0;
    do {
      byte = encoded.charCodeAt(index++) - 63;
      result += (byte & 0x1f) * shift;
      shift *= 32;
    } while (byte >= 0x20);
    if (result < 0x40000000) lng += result & 1 ? ~(result >> 1) : result >> 1;
    else lng += result & 1 ? (-result - 1) / 2 : result / 2;
    if (lat < minLat) minLat = lat;
    if (lat > maxLat) maxLat = lat;
    if (lng < minLng) minLng = lng;
    if (lng > maxLng) maxLng = lng;
  }
  return [minLng / 100000, minLat / 100000, maxLng / 100000, maxLat / 100000];
}

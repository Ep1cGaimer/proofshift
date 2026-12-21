export function selectedBounds(encoded: string): Bounds {
  const points = polyline.decode(encoded);
  let minLng = Infinity;
  let minLat = Infinity;
  let maxLng = -Infinity;
  let maxLat = -Infinity;
  for (let index = 0; index < points.length; index++) {
    const point = points[index];
    const lat = point[0];
    const lng = point[1];
    minLng = Math.min(minLng, lng);
    minLat = Math.min(minLat, lat);
    maxLng = Math.max(maxLng, lng);
    maxLat = Math.max(maxLat, lat);
  }
  return [minLng, minLat, maxLng, maxLat];
}

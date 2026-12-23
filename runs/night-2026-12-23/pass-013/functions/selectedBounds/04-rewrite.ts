export function selectedBounds(encoded: string): Bounds {
  const points = polyline.decode(encoded);
  const lngs = points.map((point) => point[1]);
  const minLng = Math.min(...lngs);
  let minLat = Infinity;
  let maxLat = -Infinity;
  let i = 0;

  for (; i + 3 < points.length; i += 4) {
    const a = points[i][0];
    const b = points[i + 1][0];
    const c = points[i + 2][0];
    const d = points[i + 3][0];
    minLat = Math.min(minLat, a, b, c, d);
    maxLat = Math.max(maxLat, a, b, c, d);
  }

  for (; i < points.length; i++) {
    const lat = points[i][0];
    minLat = Math.min(minLat, lat);
    maxLat = Math.max(maxLat, lat);
  }

  return [minLng, minLat, Math.max(...lngs), maxLat];
}

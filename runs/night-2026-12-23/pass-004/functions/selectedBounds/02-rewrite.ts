export function selectedBounds(encoded: string): Bounds {
  const points = polyline.decode(encoded);
  const lngs: number[] = [];
  lngs.length = points.length;

  let minLat = Infinity;
  let maxLat = -Infinity;

  for (let i = 0; i < points.length; i++) {
    const point = points[i];
    lngs[i] = point[1];
    const lat = point[0];
    minLat = Math.min(minLat, lat);
    maxLat = Math.max(maxLat, lat);
  }

  const minLng = Math.min(...lngs);
  return [minLng, minLat, Math.max(...lngs), maxLat];
}

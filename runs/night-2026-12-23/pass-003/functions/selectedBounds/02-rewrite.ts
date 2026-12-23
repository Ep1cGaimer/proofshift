export function selectedBounds(encoded: string): Bounds {
  const points = polyline.decode(encoded);
  const lngs = points as unknown as number[];
  let minLat = Infinity;
  let maxLat = -Infinity;

  for (let i = 0; i < points.length; i++) {
    const point = points[i];
    const lat = point[0];
    lngs[i] = point[1];
    minLat = Math.min(minLat, lat);
    maxLat = Math.max(maxLat, lat);
  }

  const minLng = Math.min(...lngs);
  return [minLng, minLat, Math.max(...lngs), maxLat];
}

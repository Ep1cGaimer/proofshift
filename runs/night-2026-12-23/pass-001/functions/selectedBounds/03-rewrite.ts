export function selectedBounds(encoded: string): Bounds {
  const points = polyline.decode(encoded);
  const length = points.length;

  if (length === 0) return [Infinity, Infinity, -Infinity, -Infinity];

  const lngs: number[] = [];
  const lats: number[] = [];
  lngs.length = length;
  lats.length = length;

  for (let i = 0; i < length; i++) {
    const [lat, lng] = points[i];
    lngs[i] = lng;
    lats[i] = lat;
  }

  return [Math.min(...lngs), Math.min(...lats), Math.max(...lngs), Math.max(...lats)];
}

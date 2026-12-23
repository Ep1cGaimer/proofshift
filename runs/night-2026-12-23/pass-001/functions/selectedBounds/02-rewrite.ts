export function selectedBounds(encoded: string): Bounds {
  const points = polyline.decode(encoded);
  const lngs: number[] = [];
  const lats: number[] = [];
  lngs.length = points.length;
  lats.length = points.length;

  for (let i = 0; i < points.length; i++) {
    const [lat, lng] = points[i];
    lngs[i] = lng;
    lats[i] = lat;
  }

  return [Math.min(...lngs), Math.min(...lats), Math.max(...lngs), Math.max(...lats)];
}

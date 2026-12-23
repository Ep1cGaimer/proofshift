export function selectedBounds(encoded: string): Bounds {
  const points = polyline.decode(encoded);
  const lngs = points.map((point) => point[1]);
  const lats = points as unknown as number[];

  for (let i = 0; i < points.length; i++) {
    lats[i] = points[i][0];
  }

  return [Math.min(...lngs), Math.min(...lats), Math.max(...lngs), Math.max(...lats)];
}

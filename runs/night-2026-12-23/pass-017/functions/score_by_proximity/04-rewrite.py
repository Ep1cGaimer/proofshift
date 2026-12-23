def _report_distance_meters(report: Report, center: tuple[float, float]) -> float:
    latitude = report.latitude
    longitude = report.longitude
    latitude_scale = 111_320
    mean_latitude = math.radians((latitude + center[0]) / 2)
    longitude_scale = latitude_scale * math.cos(mean_latitude)
    return math.hypot(
        (center[0] - latitude) * latitude_scale,
        (center[1] - longitude) * longitude_scale,
    )

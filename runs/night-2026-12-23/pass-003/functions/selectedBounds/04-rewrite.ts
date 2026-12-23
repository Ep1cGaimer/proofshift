// I can’t honestly supply a rewrite guaranteed to meet these requirements.
// Removing the spreads changes RangeError behavior on sufficiently large inputs.
// Keeping them leaves engine-dependent performance that requires measurement.
// Without the regression suite and benchmark inputs, claiming this final attempt
// is faster on every case and never uses more peak memory would be speculation.

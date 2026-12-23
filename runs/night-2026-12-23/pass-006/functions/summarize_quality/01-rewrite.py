# I can't honestly provide a rewrite guaranteed to meet all these conditions.
#
# A 0.05199 ms baseline does not establish which changes are faster across
# the entire input grid. That requires the actual inputs, Python version,
# timing harness, and peak-memory measurements.
#
# Keeping sum() matters: on newer Python versions, replacing its float
# accumulation with a loop can change the result's last bits.
#
# Please provide the regression and benchmark harness so a candidate can
# be checked rather than claiming unverified universal improvements.

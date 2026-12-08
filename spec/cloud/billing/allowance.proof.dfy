lemma lawGrantMonthNeverExceedsTheMonthlyAllowance_ensures(planCatalog: cloud__billing__plans_PlanCatalog, planKey: cloud__billing__plans_PlanKey, startsAt: int, endsAt: int, fullEndsAt: int)
  ensures (lawGrantMonthNeverExceedsTheMonthlyAllowance(planCatalog, planKey, startsAt, endsAt, fullEndsAt) == true)
{
  hide *;
  reveal lawGrantMonthNeverExceedsTheMonthlyAllowance, validWindow;
  reveal cloud__shared__types_millisPerMinute;
  if cloud__billing__plans_catalogFits(planCatalog) && validWindow(startsAt, endsAt) && endsAt <= fullEndsAt {
    reveal grantMonthAllowance;
    reveal quotient_cloud__billing__allowance;
    var minute := cloud__shared__types_millisPerMinute;
    var monthly := cloud__billing__plans_allowanceOf(planCatalog, planKey);
    FittingAllowanceIsNotNegative(planCatalog, planKey);
    assert monthly >= 0;
    var covered := (endsAt - startsAt) / minute;
    var full := (fullEndsAt - startsAt) / minute;
    assert 0 < covered <= full;
    if endsAt < fullEndsAt {
      ProratedAllowanceBound(monthly, covered, full);
      assert grantMonthAllowance(planCatalog, planKey, startsAt, endsAt, fullEndsAt) == monthly * covered / full;
    }
  }
}

lemma FittingAllowanceIsNotNegative(planCatalog: cloud__billing__plans_PlanCatalog, planKey: cloud__billing__plans_PlanKey)
  requires cloud__billing__plans_catalogFits(planCatalog)
  ensures cloud__billing__plans_allowanceOf(planCatalog, planKey) >= 0
{
  hide *;
  reveal cloud__billing__plans_allowanceOf, cloud__billing__plans_termsOf, cloud__billing__plans_soldOf, cloud__billing__plans_commercialsOf;
  reveal cloud__billing__plans_freePlan, cloud__billing__plans_catalogFits, cloud__billing__plans_commercialsFit;
}

lemma FittingUpgradeAddsAllowance(planCatalog: cloud__billing__plans_PlanCatalog, previous: cloud__billing__plans_PlanKey, target: cloud__billing__plans_PlanKey)
  requires cloud__billing__plans_catalogFits(planCatalog) && cloud__billing__plans_isUpgrade(previous, target)
  ensures cloud__billing__plans_allowanceOf(planCatalog, target) - cloud__billing__plans_allowanceOf(planCatalog, previous) > 0
{
  hide *;
  reveal cloud__billing__plans_isUpgrade, cloud__billing__plans_isPlanChange, cloud__billing__plans_isPaid, cloud__billing__plans_rankOf, cloud__billing__plans_baseTermsOf;
  reveal cloud__billing__plans_freePlan, cloud__billing__plans_plusPlan, cloud__billing__plans_proPlan;
  reveal cloud__billing__plans_allowanceOf, cloud__billing__plans_termsOf, cloud__billing__plans_soldOf, cloud__billing__plans_commercialsOf;
  reveal cloud__billing__plans_catalogFits, cloud__billing__plans_commercialsFit;
}

lemma ProratedAllowanceBound(monthly: int, covered: int, full: int)
  requires monthly >= 0 && 0 <= covered <= full && full > 0
  ensures 0 <= monthly * covered / full <= monthly
{
  hide *;
  var numerator := monthly * covered;
  assert 0 <= numerator <= monthly * full by {
    assert monthly * (full - covered) >= 0;
    assert monthly * (full - covered) == monthly * full - numerator;
  }
  var quotient := numerator / full;
  var remainder := numerator % full;
  assert numerator == quotient * full + remainder;
  assert 0 <= remainder < full;
  if quotient < 0 {
    assert (quotient + 1) * full <= 0;
    assert numerator < (quotient + 1) * full;
  }
  if quotient > monthly {
    assert (quotient - monthly) * full > 0;
    assert quotient * full > monthly * full;
  }
}

lemma lawUpgradeAddsAtMostTheDifference_ensures(planCatalog: cloud__billing__plans_PlanCatalog, previous: cloud__billing__plans_PlanKey, target: cloud__billing__plans_PlanKey, startsAt: int, endsAt: int, effectiveAt: int)
  ensures (lawUpgradeAddsAtMostTheDifference(planCatalog, previous, target, startsAt, endsAt, effectiveAt) == true)
{
  hide *;
  reveal lawUpgradeAddsAtMostTheDifference, upgradeAdjustment;
  reveal cloud__shared__types_millisPerMinute;
  reveal quotient_cloud__billing__allowance;
  var minute := cloud__shared__types_millisPerMinute;
  var total := quotient_cloud__billing__allowance((endsAt - startsAt), minute);
  var left := quotient_cloud__billing__allowance((endsAt - effectiveAt), minute);
  if cloud__billing__plans_catalogFits(planCatalog) && cloud__billing__plans_isUpgrade(previous, target) {
    FittingUpgradeAddsAllowance(planCatalog, previous, target);
  }
  if cloud__billing__plans_catalogFits(planCatalog) && cloud__billing__plans_isUpgrade(previous, target) && total > 0 && effectiveAt >= startsAt && left >= 0 {
    var difference := cloud__billing__plans_allowanceOf(planCatalog, target) - cloud__billing__plans_allowanceOf(planCatalog, previous);
    FittingUpgradeAddsAllowance(planCatalog, previous, target);
    assert difference > 0;
    assert total == (endsAt - startsAt) / minute;
    if endsAt - effectiveAt >= 0 {
      assert left == (endsAt - effectiveAt) / minute;
      QuotientMonotone(endsAt - effectiveAt, endsAt - startsAt, minute);
    } else {
      assert left <= 0;
    }
    assert 0 <= left <= total;
    ProratedAllowanceBound(difference, left, total);
    assert difference * left >= 0;
    assert upgradeAdjustment(planCatalog, previous, target, startsAt, endsAt, effectiveAt) == difference * left / total;
  }
}

lemma QuotientMonotone(smaller: int, larger: int, divisor: int)
  requires 0 <= smaller <= larger && divisor > 0
  ensures smaller / divisor <= larger / divisor
{
  hide *;
  var low := smaller / divisor;
  var high := larger / divisor;
  assert smaller == low * divisor + smaller % divisor;
  assert larger == high * divisor + larger % divisor;
  assert 0 <= smaller % divisor < divisor;
  assert 0 <= larger % divisor < divisor;
  if low > high {
    var gap := low - high - 1;
    assert gap >= 0;
    assert gap * divisor >= 0;
    assert low * divisor == gap * divisor + high * divisor + divisor;
    assert false;
  }
}

lemma initialHolds_ensures()
  ensures inv(initialHolds())
{
  hide *;
  reveal initial;
  reveal initialHolds, inv, alwaysOpenedPeriodIsPaid, alwaysUnopenedPeriodIsEmpty;
  reveal alwaysEveryMicroAccounted, alwaysOnlyAnOpenPeriodHasAvailable;
  reveal alwaysAdjustedOnlyByARenewal, alwaysOnlyARenewalIsClawedBack, isClawedBack;
}

lemma adjustForUpgrade_ensures(p: Period, target: cloud__billing__plans_PlanKey, effectiveAt: int, reviewed: int, now: int, planCatalog: cloud__billing__plans_PlanCatalog)
  ensures (inv(p) ==> canAdjustForUpgrade(p, target, effectiveAt, reviewed, planCatalog) ==> alwaysUnopenedPeriodIsEmpty(adjustForUpgrade(p, target, effectiveAt, reviewed, now, planCatalog)))
  ensures (inv(p) ==> canAdjustForUpgrade(p, target, effectiveAt, reviewed, planCatalog) ==> alwaysOpenedPeriodIsPaid(adjustForUpgrade(p, target, effectiveAt, reviewed, now, planCatalog)))
  ensures (inv(p) ==> canAdjustForUpgrade(p, target, effectiveAt, reviewed, planCatalog) ==> alwaysEveryMicroAccounted(adjustForUpgrade(p, target, effectiveAt, reviewed, now, planCatalog)))
  ensures (inv(p) ==> canAdjustForUpgrade(p, target, effectiveAt, reviewed, planCatalog) ==> alwaysOnlyAnOpenPeriodHasAvailable(adjustForUpgrade(p, target, effectiveAt, reviewed, now, planCatalog)))
  ensures (inv(p) ==> canAdjustForUpgrade(p, target, effectiveAt, reviewed, planCatalog) ==> alwaysAdjustedOnlyByARenewal(adjustForUpgrade(p, target, effectiveAt, reviewed, now, planCatalog)))
  ensures (inv(p) ==> canAdjustForUpgrade(p, target, effectiveAt, reviewed, planCatalog) ==> alwaysOnlyARenewalIsClawedBack(adjustForUpgrade(p, target, effectiveAt, reviewed, now, planCatalog)))
  ensures (inv(p) ==> canAdjustForUpgrade(p, target, effectiveAt, reviewed, planCatalog) ==> stepIdentityFixedOnceOpened(p, adjustForUpgrade(p, target, effectiveAt, reviewed, now, planCatalog)))
  ensures (inv(p) ==> canAdjustForUpgrade(p, target, effectiveAt, reviewed, planCatalog) ==> stepSpentAndForfeitedNeverReturn(p, adjustForUpgrade(p, target, effectiveAt, reviewed, now, planCatalog)))
  ensures (inv(p) ==> canAdjustForUpgrade(p, target, effectiveAt, reviewed, planCatalog) ==> stepRetiredStaysRetired(p, adjustForUpgrade(p, target, effectiveAt, reviewed, now, planCatalog)))
  ensures (inv(p) ==> canAdjustForUpgrade(p, target, effectiveAt, reviewed, planCatalog) ==> stepPlanNeverMovesDownMidPeriod(p, adjustForUpgrade(p, target, effectiveAt, reviewed, now, planCatalog)))
  ensures (inv(p) ==> canAdjustForUpgrade(p, target, effectiveAt, reviewed, planCatalog) ==> stepARefundIsFinal(p, adjustForUpgrade(p, target, effectiveAt, reviewed, now, planCatalog)))
  ensures (inv(p) ==> canAdjustForUpgrade(p, target, effectiveAt, reviewed, planCatalog) ==> stepOnlyAWonDisputeReopens(p, "adjustForUpgrade", adjustForUpgrade(p, target, effectiveAt, reviewed, now, planCatalog)))
{
  if inv(p) && canAdjustForUpgrade(p, target, effectiveAt, reviewed, planCatalog) {
    lawUpgradeAddsAtMostTheDifference_ensures(planCatalog, p.planKey, target, p.startsAt, p.endsAt, effectiveAt);
    assert lawUpgradeAddsAtMostTheDifference(planCatalog, p.planKey, target, p.startsAt, p.endsAt, effectiveAt);
    assert reviewed >= 0;
  }
}

lemma lawUpgradeAtTheStartAddsTheWholeDifference_ensures(planCatalog: cloud__billing__plans_PlanCatalog, previous: cloud__billing__plans_PlanKey, target: cloud__billing__plans_PlanKey, startsAt: int, endsAt: int)
  ensures (lawUpgradeAtTheStartAddsTheWholeDifference(planCatalog, previous, target, startsAt, endsAt) == true)
{
  if cloud__billing__plans_isUpgrade(previous, target) && validWindow(startsAt, endsAt) {
    var minute := cloud__shared__types_millisPerMinute;
    var total := quotient_cloud__billing__allowance((endsAt - startsAt), minute);
    assert endsAt - startsAt >= minute;
    assert total == (endsAt - startsAt) / minute;
    assert total >= 1 by {
      var r := (endsAt - startsAt) % minute;
      assert endsAt - startsAt == total * minute + r;
      assert 0 <= r < minute;
      if total <= 0 { assert total * minute <= 0; }
    }
    var difference := cloud__billing__plans_allowanceOf(planCatalog, target) - cloud__billing__plans_allowanceOf(planCatalog, previous);
    WholeShareOfTheWindow(difference, total);
    assert upgradeAdjustment(planCatalog, previous, target, startsAt, endsAt, startsAt) == quotient_cloud__billing__allowance(difference * total, total);
  }
}

lemma WholeShareOfTheWindow(difference: int, total: int)
  requires total > 0
  ensures quotient_cloud__billing__allowance(difference * total, total) == difference
{
  hide *;
  reveal quotient_cloud__billing__allowance;
  if difference >= 0 {
    MultipleDividesBack(difference, total);
  } else {
    MultipleDividesBack(-difference, total);
    assert difference * total < 0 by { assert (-difference) * total > 0; }
    assert -(difference * total) == (-difference) * total;
  }
}

lemma MultipleDividesBack(n: int, d: int)
  requires n >= 0 && d > 0
  ensures n * d >= 0 && (n * d) / d == n
{
  var m := n * d;
  ProductNotNegative(n, d);
  var q := m / d;
  var r := m % d;
  assert m == d * q + r;
  assert 0 <= r < d;
  var k := n - q;
  Distribute(n, q, d);
  assert k * d == r;
  if k >= 1 {
    ProductNotNegative(k - 1, d);
    Distribute(k, 1, d);
    assert k * d >= d;
  } else if k <= -1 {
    ProductNotNegative(-k - 1, d);
    Distribute(-k, 1, d);
    assert (-k) * d >= d;
    assert k * d == -((-k) * d);
  }
}

lemma ProductNotNegative(a: int, b: int)
  requires a >= 0 && b >= 0
  ensures a * b >= 0
{
}

lemma Distribute(a: int, b: int, d: int)
  ensures (a - b) * d == a * d - b * d && d * b == b * d
{
}

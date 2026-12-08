lemma confirm_ensures(c: Command, by_: core__sessions_SessionOwner, sub: cloud__billing__subscriptions_Subscription, kind: cloud__billing__subscriptions_CommandKind, commandId: string, quoteId: string, expectedRevision: int, attachmentProviderId: string, digest: string, freshOwner: bool)
  ensures (inv(c) ==> canConfirm(c, by_, sub, kind, commandId, quoteId, expectedRevision, attachmentProviderId, digest, freshOwner) ==> alwaysQuoteIsTheReviewedEstimate(confirm(c, by_, sub, kind, commandId, quoteId, expectedRevision, attachmentProviderId, digest, freshOwner).state))
  ensures (inv(c) ==> canConfirm(c, by_, sub, kind, commandId, quoteId, expectedRevision, attachmentProviderId, digest, freshOwner) ==> alwaysCommandIsWellFormed(confirm(c, by_, sub, kind, commandId, quoteId, expectedRevision, attachmentProviderId, digest, freshOwner).state))
  ensures (inv(c) ==> canConfirm(c, by_, sub, kind, commandId, quoteId, expectedRevision, attachmentProviderId, digest, freshOwner) ==> alwaysConfigurationWaitsForItsSchedule(confirm(c, by_, sub, kind, commandId, quoteId, expectedRevision, attachmentProviderId, digest, freshOwner).state))
  ensures (inv(c) ==> canConfirm(c, by_, sub, kind, commandId, quoteId, expectedRevision, attachmentProviderId, digest, freshOwner) ==> alwaysVerifiedAttachmentKeepsItsOrigin(confirm(c, by_, sub, kind, commandId, quoteId, expectedRevision, attachmentProviderId, digest, freshOwner).state))
  ensures (inv(c) ==> canConfirm(c, by_, sub, kind, commandId, quoteId, expectedRevision, attachmentProviderId, digest, freshOwner) ==> alwaysReceiptIsSound(confirm(c, by_, sub, kind, commandId, quoteId, expectedRevision, attachmentProviderId, digest, freshOwner).state))
  ensures (inv(c) ==> canConfirm(c, by_, sub, kind, commandId, quoteId, expectedRevision, attachmentProviderId, digest, freshOwner) ==> alwaysOutcomeFollowsTheReceipt(confirm(c, by_, sub, kind, commandId, quoteId, expectedRevision, attachmentProviderId, digest, freshOwner).state))
  ensures (inv(c) ==> canConfirm(c, by_, sub, kind, commandId, quoteId, expectedRevision, attachmentProviderId, digest, freshOwner) ==> stepStartedCommandIsFixed(c, confirm(c, by_, sub, kind, commandId, quoteId, expectedRevision, attachmentProviderId, digest, freshOwner).state))
  ensures (inv(c) ==> canConfirm(c, by_, sub, kind, commandId, quoteId, expectedRevision, attachmentProviderId, digest, freshOwner) ==> stepReceiptKeepsItsRules(c, "confirm", confirm(c, by_, sub, kind, commandId, quoteId, expectedRevision, attachmentProviderId, digest, freshOwner).state))
  ensures (inv(c) ==> canConfirm(c, by_, sub, kind, commandId, quoteId, expectedRevision, attachmentProviderId, digest, freshOwner) ==> stepSlotFollowsTheCommand(c, confirm(c, by_, sub, kind, commandId, quoteId, expectedRevision, attachmentProviderId, digest, freshOwner).state, confirm(c, by_, sub, kind, commandId, quoteId, expectedRevision, attachmentProviderId, digest, freshOwner).out))
  ensures (inv(c) ==> canConfirm(c, by_, sub, kind, commandId, quoteId, expectedRevision, attachmentProviderId, digest, freshOwner) ==> stepAllowanceAdjustedOnceByAPaidUpgrade(c, confirm(c, by_, sub, kind, commandId, quoteId, expectedRevision, attachmentProviderId, digest, freshOwner).state, confirm(c, by_, sub, kind, commandId, quoteId, expectedRevision, attachmentProviderId, digest, freshOwner).out))
  ensures (inv(c) ==> canConfirm(c, by_, sub, kind, commandId, quoteId, expectedRevision, attachmentProviderId, digest, freshOwner) ==> stepDowngradeScheduledOnApply(c, confirm(c, by_, sub, kind, commandId, quoteId, expectedRevision, attachmentProviderId, digest, freshOwner).state, confirm(c, by_, sub, kind, commandId, quoteId, expectedRevision, attachmentProviderId, digest, freshOwner).out))
{
  if inv(c) && canConfirm(c, by_, sub, kind, commandId, quoteId, expectedRevision, attachmentProviderId, digest, freshOwner) {
    var done := confirm(c, by_, sub, kind, commandId, quoteId, expectedRevision, attachmentProviderId, digest, freshOwner);
    var claimed := ClaimSlot(kind, commandId, expectedRevision);
    assert !holdsSlot(c) && holdsSlot(done.state);
    assert done.out == [claimed];
    assert isSlotClaim(claimed) && !isSlotRelease(claimed);
    assert namesCommand(done.state, claimed);
    assert claimed in done.out;
    assert forall e :: e in done.out ==> e == claimed;
    assert stepSlotFollowsTheCommand(c, done.state, done.out);
  }
}

lemma expireConfiguration_ensures(c: Command)
  ensures (inv(c) ==> canExpireConfiguration(c) ==> alwaysQuoteIsTheReviewedEstimate(expireConfiguration(c).state))
  ensures (inv(c) ==> canExpireConfiguration(c) ==> alwaysCommandIsWellFormed(expireConfiguration(c).state))
  ensures (inv(c) ==> canExpireConfiguration(c) ==> alwaysConfigurationWaitsForItsSchedule(expireConfiguration(c).state))
  ensures (inv(c) ==> canExpireConfiguration(c) ==> alwaysVerifiedAttachmentKeepsItsOrigin(expireConfiguration(c).state))
  ensures (inv(c) ==> canExpireConfiguration(c) ==> alwaysReceiptIsSound(expireConfiguration(c).state))
  ensures (inv(c) ==> canExpireConfiguration(c) ==> alwaysOutcomeFollowsTheReceipt(expireConfiguration(c).state))
  ensures (inv(c) ==> canExpireConfiguration(c) ==> stepStartedCommandIsFixed(c, expireConfiguration(c).state))
  ensures (inv(c) ==> canExpireConfiguration(c) ==> stepReceiptKeepsItsRules(c, "expireConfiguration", expireConfiguration(c).state))
  ensures (inv(c) ==> canExpireConfiguration(c) ==> stepSlotFollowsTheCommand(c, expireConfiguration(c).state, expireConfiguration(c).out))
  ensures (inv(c) ==> canExpireConfiguration(c) ==> stepAllowanceAdjustedOnceByAPaidUpgrade(c, expireConfiguration(c).state, expireConfiguration(c).out))
  ensures (inv(c) ==> canExpireConfiguration(c) ==> stepDowngradeScheduledOnApply(c, expireConfiguration(c).state, expireConfiguration(c).out))
{
  if inv(c) && canExpireConfiguration(c) {
    var done := expireConfiguration(c);
    var released := ReleaseSlot(c.commandId);
    assert holdsSlot(c) && !holdsSlot(done.state);
    assert done.out == [released];
    assert isSlotRelease(released) && !isSlotClaim(released);
    assert namesCommand(done.state, released);
    assert released in done.out;
    assert forall e :: e in done.out ==> e == released;
    assert stepSlotFollowsTheCommand(c, done.state, done.out);
  }
}

lemma finish_ensures(c: Command, invoice: UpgradeInvoice, resultRevision: int)
  ensures (inv(c) ==> canFinish(c, invoice, resultRevision) ==> alwaysQuoteIsTheReviewedEstimate(finish(c, invoice, resultRevision).state))
  ensures (inv(c) ==> canFinish(c, invoice, resultRevision) ==> alwaysCommandIsWellFormed(finish(c, invoice, resultRevision).state))
  ensures (inv(c) ==> canFinish(c, invoice, resultRevision) ==> alwaysConfigurationWaitsForItsSchedule(finish(c, invoice, resultRevision).state))
  ensures (inv(c) ==> canFinish(c, invoice, resultRevision) ==> alwaysVerifiedAttachmentKeepsItsOrigin(finish(c, invoice, resultRevision).state))
  ensures (inv(c) ==> canFinish(c, invoice, resultRevision) ==> alwaysReceiptIsSound(finish(c, invoice, resultRevision).state))
  ensures (inv(c) ==> canFinish(c, invoice, resultRevision) ==> alwaysOutcomeFollowsTheReceipt(finish(c, invoice, resultRevision).state))
  ensures (inv(c) ==> canFinish(c, invoice, resultRevision) ==> stepStartedCommandIsFixed(c, finish(c, invoice, resultRevision).state))
  ensures (inv(c) ==> canFinish(c, invoice, resultRevision) ==> stepReceiptKeepsItsRules(c, "finish", finish(c, invoice, resultRevision).state))
  ensures (inv(c) ==> canFinish(c, invoice, resultRevision) ==> stepSlotFollowsTheCommand(c, finish(c, invoice, resultRevision).state, finish(c, invoice, resultRevision).out))
  ensures (inv(c) ==> canFinish(c, invoice, resultRevision) ==> stepAllowanceAdjustedOnceByAPaidUpgrade(c, finish(c, invoice, resultRevision).state, finish(c, invoice, resultRevision).out))
  ensures (inv(c) ==> canFinish(c, invoice, resultRevision) ==> stepDowngradeScheduledOnApply(c, finish(c, invoice, resultRevision).state, finish(c, invoice, resultRevision).out))
{
  if inv(c) && canFinish(c, invoice, resultRevision) {
    var done := finish(c, invoice, resultRevision);
    var ending := outcomeOf(c, invoice);
    var released := ReleaseSlot(c.commandId);
    assert holdsSlot(c);
    assert !c.phase.Applied?;
    assert done.state.phase == ending;
    assert namesCommand(done.state, released);
    if ending.Applied? && c.kind.UpgradeCommand? {
      var adjusted := AdjustAllowance(c.quote.targetPlanKey, c.quote.effectiveAt, c.quote.adjustment);
      assert quoteFits(c.kind, c.quote);
      assert adjustsAsQuoted(done.state, adjusted);
      assert done.out == [adjusted, released];
      assert adjusted in done.out && released in done.out;
      assert forall e :: e in done.out ==> e == adjusted || e == released;
    } else if ending.Applied? && c.kind.DowngradeCommand? {
      var scheduled := ScheduleDowngrade(c.commandId, c.quote.targetPlanKey);
      assert namesCommand(done.state, scheduled) && schedulesAsQuoted(done.state, scheduled);
      assert done.out == [scheduled, released];
      assert done.out[0] == scheduled;
      assert scheduled in done.out && released in done.out;
      assert forall e :: e in done.out ==> e == scheduled || e == released;
    } else if ending.AwaitingPayment? {
      assert done.out == [];
    } else {
      assert done.out == [released];
      assert released in done.out;
      assert forall e :: e in done.out ==> e == released;
    }
    assert stepSlotFollowsTheCommand(c, done.state, done.out);
    assert stepAllowanceAdjustedOnceByAPaidUpgrade(c, done.state, done.out);
    assert stepDowngradeScheduledOnApply(c, done.state, done.out);
  }
}

lemma review_ensures(c: Command, sub: cloud__billing__subscriptions_Subscription, kind: cloud__billing__subscriptions_CommandKind, targetPlanKey: cloud__billing__plans_PlanKey, quoteId: string, dueNowCents: int, freshOwner: bool, planCatalog: cloud__billing__plans_PlanCatalog)
  ensures (inv(c) ==> canReview(c, sub, kind, targetPlanKey, quoteId, dueNowCents, freshOwner, planCatalog) ==> alwaysQuoteIsTheReviewedEstimate(review(c, sub, kind, targetPlanKey, quoteId, dueNowCents, freshOwner, planCatalog)))
  ensures (inv(c) ==> canReview(c, sub, kind, targetPlanKey, quoteId, dueNowCents, freshOwner, planCatalog) ==> alwaysCommandIsWellFormed(review(c, sub, kind, targetPlanKey, quoteId, dueNowCents, freshOwner, planCatalog)))
  ensures (inv(c) ==> canReview(c, sub, kind, targetPlanKey, quoteId, dueNowCents, freshOwner, planCatalog) ==> alwaysConfigurationWaitsForItsSchedule(review(c, sub, kind, targetPlanKey, quoteId, dueNowCents, freshOwner, planCatalog)))
  ensures (inv(c) ==> canReview(c, sub, kind, targetPlanKey, quoteId, dueNowCents, freshOwner, planCatalog) ==> alwaysVerifiedAttachmentKeepsItsOrigin(review(c, sub, kind, targetPlanKey, quoteId, dueNowCents, freshOwner, planCatalog)))
  ensures (inv(c) ==> canReview(c, sub, kind, targetPlanKey, quoteId, dueNowCents, freshOwner, planCatalog) ==> alwaysReceiptIsSound(review(c, sub, kind, targetPlanKey, quoteId, dueNowCents, freshOwner, planCatalog)))
  ensures (inv(c) ==> canReview(c, sub, kind, targetPlanKey, quoteId, dueNowCents, freshOwner, planCatalog) ==> alwaysOutcomeFollowsTheReceipt(review(c, sub, kind, targetPlanKey, quoteId, dueNowCents, freshOwner, planCatalog)))
  ensures (inv(c) ==> canReview(c, sub, kind, targetPlanKey, quoteId, dueNowCents, freshOwner, planCatalog) ==> stepStartedCommandIsFixed(c, review(c, sub, kind, targetPlanKey, quoteId, dueNowCents, freshOwner, planCatalog)))
  ensures (inv(c) ==> canReview(c, sub, kind, targetPlanKey, quoteId, dueNowCents, freshOwner, planCatalog) ==> stepReceiptKeepsItsRules(c, "review", review(c, sub, kind, targetPlanKey, quoteId, dueNowCents, freshOwner, planCatalog)))
  ensures (inv(c) ==> canReview(c, sub, kind, targetPlanKey, quoteId, dueNowCents, freshOwner, planCatalog) ==> stepSlotFollowsTheCommand(c, review(c, sub, kind, targetPlanKey, quoteId, dueNowCents, freshOwner, planCatalog), []))
  ensures (inv(c) ==> canReview(c, sub, kind, targetPlanKey, quoteId, dueNowCents, freshOwner, planCatalog) ==> stepAllowanceAdjustedOnceByAPaidUpgrade(c, review(c, sub, kind, targetPlanKey, quoteId, dueNowCents, freshOwner, planCatalog), []))
  ensures (inv(c) ==> canReview(c, sub, kind, targetPlanKey, quoteId, dueNowCents, freshOwner, planCatalog) ==> stepDowngradeScheduledOnApply(c, review(c, sub, kind, targetPlanKey, quoteId, dueNowCents, freshOwner, planCatalog), []))
{
  if inv(c) && canReview(c, sub, kind, targetPlanKey, quoteId, dueNowCents, freshOwner, planCatalog) {
    var after := review(c, sub, kind, targetPlanKey, quoteId, dueNowCents, freshOwner, planCatalog);
    var q := after.quote;
    var effectiveAt := if kind.UpgradeCommand? then nowOf(c) else sub.periodEnd;
    assert q == quoteOf(planCatalog, sub, kind, targetPlanKey, quoteId, dueNowCents, nowOf(c));
    assert q.effectiveAt == effectiveAt;
    CommandsUpgradeAdjustmentFits(planCatalog, sub.planKey, targetPlanKey, sub.periodStart, sub.periodEnd, effectiveAt);
    assert q.adjustment >= 0;
    assert !kind.UpgradeCommand? ==> !cloud__billing__plans_isUpgrade(sub.planKey, targetPlanKey);
    assert !kind.UpgradeCommand? ==> q.adjustment == 0;
    assert cloud__billing__plans_isPaid(targetPlanKey);
    CommandsPaidPlanHasCents(planCatalog, targetPlanKey);
    assert q.recurringCents > 0;
    assert quoteFits(kind, q);
    assert alwaysQuoteIsTheReviewedEstimate(after);
  }
}

lemma CommandsUpgradeAdjustmentFits(planCatalog: cloud__billing__plans_PlanCatalog, previous: cloud__billing__plans_PlanKey, target: cloud__billing__plans_PlanKey, startsAt: int, endsAt: int, effectiveAt: int)
  requires cloud__billing__plans_catalogFits(planCatalog)
  ensures cloud__billing__allowance_upgradeAdjustment(planCatalog, previous, target, startsAt, endsAt, effectiveAt) >= 0
  ensures !cloud__billing__plans_isUpgrade(previous, target) ==> cloud__billing__allowance_upgradeAdjustment(planCatalog, previous, target, startsAt, endsAt, effectiveAt) == 0
{
  var minute := cloud__shared__types_millisPerMinute;
  var total := cloud__billing__allowance_quotient_cloud__billing__allowance(endsAt - startsAt, minute);
  var left := cloud__billing__allowance_quotient_cloud__billing__allowance(endsAt - effectiveAt, minute);
  if cloud__billing__plans_isUpgrade(previous, target) && total > 0 && effectiveAt >= startsAt && left >= 0 {
    var difference := cloud__billing__plans_allowanceOf(planCatalog, target) - cloud__billing__plans_allowanceOf(planCatalog, previous);
    assert previous.PlusMonthly? && target.ProMonthly?;
    assert difference == planCatalog.pro.allowanceMicros - planCatalog.plus.allowanceMicros;
    assert difference > 0;
    var product := difference * left;
    CommandsProductNotNegative(difference, left);
    assert product >= 0;
    assert cloud__billing__allowance_quotient_cloud__billing__allowance(product, total) == product / total;
  }
}

lemma CommandsProductNotNegative(a: int, b: int)
  requires a >= 0 && b >= 0
  ensures a * b >= 0
{
}

lemma CommandsPaidPlanHasCents(planCatalog: cloud__billing__plans_PlanCatalog, key: cloud__billing__plans_PlanKey)
  requires cloud__billing__plans_catalogFits(planCatalog) && cloud__billing__plans_isPaid(key)
  ensures cloud__billing__plans_amountCentsOf(planCatalog, key) > 0
{
  var sold := cloud__billing__plans_soldOf(planCatalog, key);
  assert sold == planCatalog.plus || sold == planCatalog.pro;
  assert cloud__billing__plans_commercialsFit(sold);
  var price := sold.priceMicros;
  assert cloud__billing__plans_priceOf(planCatalog, key) == price;
  assert cloud__shared__types_microsPerCent == 10000;
  assert price > 0;
  var cents := cloud__shared__types_quotient_cloud__shared__types(price, 10000);
  assert cents == price / 10000;
  assert cloud__shared__types_remainder_cloud__shared__types(price, 10000) == 0;
  assert price == 10000 * cents;
  if cents <= 0 {
    assert 10000 * cents <= 0;
    assert false;
  }
}

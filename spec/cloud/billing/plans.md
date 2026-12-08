# Plan catalog

The plans the cloud sells, what each includes and the request rates each
allows. The plan keys, their order and their request rates (`v1`) are fixed
in code. The name, monthly price and monthly allowance of each paid plan are
the deployment's plan catalog: a profile may set them for each environment,
and a profile that sets none sells today's catalog, Plus at $30 with $25
included and Pro at $100 with $90 included. Sources are develop
`packages/cloud/shared/src/lib/services/subscription-catalog.ts` (plans,
prices, allowances), `org-rate-limits.ts` (rates per class) and
`lib/voice-session/config.ts` (the realtime speech day). Downstream readers
are the products' plan screens, which list the paid plans by price and choose
an upgrade or a downgrade by order. `spec/cloud/deployment.md` checks at
start-up that the payment provider sells each paid plan at these terms;
which plan an organization has is `spec/cloud/billing/entitlements.md`.

## Story: Offer the paid plans as the provider sells them

> As a person choosing a plan, I want to see each paid plan with its monthly
> price and what it includes, so that I know what I pay for before I pay.

### A plan is free, Plus or Pro, and only Plus and Pro are paid

Free is what an account has without a subscription or a grant. Paid plans
are sold monthly in US dollars, one seat, without trial. The shell renders
the keys as `free`, `plus_monthly` and `pro_monthly`; an unknown key on the
wire is refused by the schema before any spec sees it. A plan's rank and
request rates come from its key; its name, price and allowance come from the
deployment's plan catalog, and the free plan's from no catalog.

```quint
import types.* from "../shared/types"
type PlanKey = Free | PlusMonthly | ProMonthly
type PlanTerms = { name: str, rank: int, priceMicros: Micros, allowanceMicros: Micros, completionsRpm: int, standardRpm: int }
type PlanCommercials = { name: str, priceMicros: Micros, allowanceMicros: Micros }
type PlanCatalog = { plus: PlanCommercials, pro: PlanCommercials }
pure val catalogVersion: str = "v1"
pure val freePlan: PlanTerms = { name: "Free", rank: 0, priceMicros: 0, allowanceMicros: 0, completionsRpm: 60, standardRpm: 30 }
pure val plusPlan: PlanTerms = { name: "Plus", rank: 1, priceMicros: 30000000, allowanceMicros: 25000000, completionsRpm: 120, standardRpm: 60 }
pure val proPlan: PlanTerms = { name: "Pro", rank: 2, priceMicros: 100000000, allowanceMicros: 90000000, completionsRpm: 300, standardRpm: 120 }
pure def baseTermsOf(key: PlanKey): PlanTerms = if (key == ProMonthly) proPlan else if (key == PlusMonthly) plusPlan else freePlan
pure def commercialsOf(t: PlanTerms): PlanCommercials = { name: t.name, priceMicros: t.priceMicros, allowanceMicros: t.allowanceMicros }
pure val defaultCatalog: PlanCatalog = { plus: commercialsOf(plusPlan), pro: commercialsOf(proPlan) }
pure def soldOf(planCatalog: PlanCatalog, key: PlanKey): PlanCommercials =
  if (key == ProMonthly) planCatalog.pro else if (key == PlusMonthly) planCatalog.plus else commercialsOf(freePlan)
pure def termsOf(planCatalog: PlanCatalog, key: PlanKey): PlanTerms = {
  val base = baseTermsOf(key)
  val sold = soldOf(planCatalog, key)
  { ...base, name: sold.name, priceMicros: sold.priceMicros, allowanceMicros: sold.allowanceMicros }
}
pure def isPaid(key: PlanKey): bool = key != Free
```

### A plan catalog fits only when each paid plan has a name, costs whole cents and includes a positive allowance below its price, and Pro costs and includes more than Plus

A profile whose catalog does not fit is refused before anything is served
(`spec/cloud/deployment.md`); every rule below holds for every catalog that
fits, and today's catalog fits.

```quint
pure def commercialsFit(c: PlanCommercials): bool =
  c.name != "" and c.priceMicros > 0 and isWholeCents(c.priceMicros) and c.allowanceMicros > 0 and c.allowanceMicros < c.priceMicros
pure def catalogFits(planCatalog: PlanCatalog): bool =
  commercialsFit(planCatalog.plus) and commercialsFit(planCatalog.pro) and planCatalog.plus.name != planCatalog.pro.name
  and planCatalog.plus.priceMicros < planCatalog.pro.priceMicros and planCatalog.plus.allowanceMicros < planCatalog.pro.allowanceMicros
pure def lawTodaysCatalogFits(planCatalog: PlanCatalog): bool = planCatalog == defaultCatalog implies catalogFits(planCatalog)
pure val planCatalogValues: Set[PlanCatalog] = Set(defaultCatalog,
  { plus: { name: "Basic", priceMicros: 19000000, allowanceMicros: 15000000 }, pro: { name: "Premium", priceMicros: 99000000, allowanceMicros: 85000000 } },
  { plus: { name: "Basic", priceMicros: 99000000, allowanceMicros: 85000000 }, pro: { name: "Premium", priceMicros: 19000000, allowanceMicros: 15000000 } })
```

### Only the free plan is free, and a paid plan costs whole cents each month

The wire carries the price as `amountCents`, so a price that is not a whole
number of cents could not be sold as written.

```quint
pure def priceOf(planCatalog: PlanCatalog, key: PlanKey): Micros = termsOf(planCatalog, key).priceMicros
pure def amountCentsOf(planCatalog: PlanCatalog, key: PlanKey): int = centsOf(priceOf(planCatalog, key))
pure def lawOnlyTheFreePlanIsFree(planCatalog: PlanCatalog, key: PlanKey): bool = catalogFits(planCatalog) implies ((priceOf(planCatalog, key) == 0) iff not(isPaid(key)))
pure def lawPriceIsWholeCents(planCatalog: PlanCatalog, key: PlanKey): bool = catalogFits(planCatalog) implies isWholeCents(priceOf(planCatalog, key))
```

### Every paid plan includes a monthly allowance smaller than its price, and the free plan includes none

The allowance is spent before credits and expires at the end of its period
(`spec/cloud/billing/allowance.md`); it is never carried over. Keeping it
below the price means a plan never gives away more than it earns.

```quint
pure def allowanceOf(planCatalog: PlanCatalog, key: PlanKey): Micros = termsOf(planCatalog, key).allowanceMicros
pure def hasAllowance(planCatalog: PlanCatalog, key: PlanKey): bool = allowanceOf(planCatalog, key) > 0
pure def lawAllowanceOnlyWithAPaidPlan(planCatalog: PlanCatalog, key: PlanKey): bool = catalogFits(planCatalog) implies (hasAllowance(planCatalog, key) iff isPaid(key))
pure def lawAllowanceBelowPrice(planCatalog: PlanCatalog, key: PlanKey): bool =
  catalogFits(planCatalog) implies (allowanceOf(planCatalog, key) >= 0 and (isPaid(key) implies allowanceOf(planCatalog, key) < priceOf(planCatalog, key)))
```

### The plan list shows the paid plans cheapest first, then Free

The public plan list includes Plus and includes Pro when its provider price
and product are configured in this deployment, sorted by their amounts in the
deployment's plan catalog, and then the Free plan, once, last. Free has no
price and no allowance, so the list carries none for it. Checkout and plan
changes require a configured provider binding for their paid plans, and Free
has nothing to check out.

The public plan list answers `{plans: [...]}`. Each paid plan is `{key, name,
amountCents, currency: "usd", interval: "month", allowance: {amountUsd}}`.
`allowance.amountUsd` is `allowanceMicros` / 1,000,000 written as a decimal
string with exactly six fraction digits (25000000 → `"25.000000"`). The Free
plan is `{key: "free", name}` and nothing else. Names, amounts and allowances
are the deployment's plan catalog. The order follows the amounts, not the
keys, so it stays right for any catalog, including one that does not fit and
that no deployment would serve.

```quint
type OfferTerms = NoTerms | Terms({ amountCents: int, allowanceMicros: Micros })
type PlanOffer = { key: PlanKey, name: str, terms: OfferTerms }
pure val paidPlanKeys: List[PlanKey] = List(PlusMonthly, ProMonthly)
pure def offerOf(planCatalog: PlanCatalog, key: PlanKey): PlanOffer =
  if (isPaid(key)) { key: key, name: termsOf(planCatalog, key).name, terms: Terms({ amountCents: amountCentsOf(planCatalog, key), allowanceMicros: allowanceOf(planCatalog, key) }) }
  else { key: Free, name: freePlan.name, terms: NoTerms }
pure def offerAmount(offer: PlanOffer): int = {
  val terms = offer.terms
  match terms { | Terms(t) => t.amountCents | NoTerms => 0 }
}
pure def paidOffers(planCatalog: PlanCatalog, proConfigured: bool): List[PlanOffer] = {
  val plus = offerOf(planCatalog, PlusMonthly)
  val pro = offerOf(planCatalog, ProMonthly)
  if (not(proConfigured)) List(plus) else if (offerAmount(pro) < offerAmount(plus)) List(pro, plus) else List(plus, pro)
}
pure def planOffers(planCatalog: PlanCatalog): List[PlanOffer] = paidOffers(planCatalog, true).append(offerOf(planCatalog, Free))
pure def availablePlanOffers(planCatalog: PlanCatalog, proConfigured: bool): List[PlanOffer] =
  paidOffers(planCatalog, proConfigured).append(offerOf(planCatalog, Free))
pure def lawOnlyPaidPlansAreOffered(key: PlanKey): bool = paidPlanKeys.includes(key) iff isPaid(key)
pure def lawFreeIsOfferedLast(planCatalog: PlanCatalog, proConfigured: bool): bool = {
  val offers = availablePlanOffers(planCatalog, proConfigured)
  offers.nthOr(offers.length() - 1, offerOf(planCatalog, PlusMonthly)).key == Free
}
pure def lawFreeIsOfferedOnlyLast(planCatalog: PlanCatalog, proConfigured: bool, offerIndex: int): bool = {
  val offers = availablePlanOffers(planCatalog, proConfigured)
  (offerIndex >= 0 and offerIndex + 1 < offers.length()) implies offers.nthOr(offerIndex, offerOf(planCatalog, Free)).key != Free
}
pure def lawFreeHasNoTerms(planCatalog: PlanCatalog, key: PlanKey): bool = (offerOf(planCatalog, key).terms == NoTerms) iff not(isPaid(key))
pure def lawPaidOffersAreCheapestFirst(planCatalog: PlanCatalog, proConfigured: bool, offerIndex: int): bool = {
  val paid = paidOffers(planCatalog, proConfigured)
  (offerIndex >= 0 and offerIndex + 1 < paid.length())
    implies offerAmount(paid.nthOr(offerIndex, offerOf(planCatalog, Free))) <= offerAmount(paid.nthOr(offerIndex + 1, offerOf(planCatalog, Free)))
}
pure def lawOffersAreCheapestFirst(planCatalog: PlanCatalog, offerIndex: int): bool =
  (catalogFits(planCatalog) and offerIndex >= 0 and offerIndex + 1 < planOffers(planCatalog).length() - 1)
    implies offerAmount(planOffers(planCatalog).nthOr(offerIndex, offerOf(planCatalog, Free))) < offerAmount(planOffers(planCatalog).nthOr(offerIndex + 1, offerOf(planCatalog, Free)))
pure val offerIndexValues = Set(0, 1)
```

## Story: Move between plans in one order

> As a subscriber, I want a plan change called an upgrade only when I get
> more, so that I am never charged more now for a plan that gives me less.

### Plans rank free below Plus below Pro, and a higher rank costs more, includes a larger allowance and never allows fewer requests

```quint
pure def rankOf(key: PlanKey): int = baseTermsOf(key).rank
pure def lawHigherRankIncludesMore(planCatalog: PlanCatalog, a: PlanKey, b: PlanKey): bool =
  (catalogFits(planCatalog) and rankOf(a) < rankOf(b)) implies (priceOf(planCatalog, a) < priceOf(planCatalog, b) and allowanceOf(planCatalog, a) < allowanceOf(planCatalog, b)
    and baseTermsOf(a).completionsRpm <= baseTermsOf(b).completionsRpm and baseTermsOf(a).standardRpm <= baseTermsOf(b).standardRpm)
pure def lawRankIdentifiesThePlan(a: PlanKey, b: PlanKey): bool = rankOf(a) == rankOf(b) implies a == b
```

### Every change from one paid plan to another is an upgrade or a downgrade, by rank, and the reverse change goes the other way

Moving to the free plan is a cancellation and moving from it is a checkout;
neither is a plan change (`spec/cloud/billing/subscriptionCommands.md`,
`spec/cloud/billing/checkout.md`).

```quint
pure def isPlanChange(source: PlanKey, target: PlanKey): bool = isPaid(source) and isPaid(target) and source != target
pure def isUpgrade(source: PlanKey, target: PlanKey): bool = isPlanChange(source, target) and rankOf(target) > rankOf(source)
pure def isDowngrade(source: PlanKey, target: PlanKey): bool = isPlanChange(source, target) and rankOf(target) < rankOf(source)
pure def lawEveryPlanChangeHasADirection(source: PlanKey, target: PlanKey): bool = isPlanChange(source, target) implies (isUpgrade(source, target) != isDowngrade(source, target))
pure def lawDowngradeUndoesUpgrade(source: PlanKey, target: PlanKey): bool = isUpgrade(source, target) iff isDowngrade(target, source)
```

## Story: Limit requests by plan

> As the operator, I want each plan to allow a fixed number of requests a
> minute in each class, so that one account cannot crowd out the others.

### Each plan allows a positive number of requests a minute in each of two classes, each class under its own limit name

Chat completions are one class; batch speech, maps and every other metered
route are the standard class. The plan is the organization's effective plan
(`spec/cloud/billing/entitlements.md`), and the organization id is the
subject. A plan change applies the new limit in the current window
(`spec/cloud/shared/rateLimit.md`). An active verified account with a direct
complimentary compute grant skips its organization plan counter for chat
and speech. Credential, ingress, Maps and other service limits still apply.

```quint
type RateClass = CompletionsRequests | StandardRequests
pure val planRateWindow: Millis = millisPerMinute
pure def requestsPerMinute(key: PlanKey, rateClass: RateClass): int = if (rateClass == CompletionsRequests) baseTermsOf(key).completionsRpm else baseTermsOf(key).standardRpm
pure def planRateLimitName(rateClass: RateClass): str = if (rateClass == CompletionsRequests) "planCompletions" else "planStandard"
pure def organizationRateApplies(complimentaryCompute: bool, computeRequest: bool): bool =
  not(complimentaryCompute and computeRequest)
pure def lawOnlyApprovedComputeCanOmitThePlanRate(complimentaryCompute: bool, computeRequest: bool): bool =
  not(organizationRateApplies(complimentaryCompute, computeRequest)) implies (complimentaryCompute and computeRequest)
pure def lawEveryPlanAllowsSomeRequests(key: PlanKey, rateClass: RateClass): bool = requestsPerMinute(key, rateClass) > 0
pure def lawClassesNeverShareALimit(a: RateClass, b: RateClass): bool = planRateLimitName(a) == planRateLimitName(b) implies a == b
```

## Story: Share realtime speech fairly

> As the operator, I want ordinary accounts to share a daily speech limit
> across their devices and every live session to have a deadline, so that
> each window is checked against the access I approved.

### Without complimentary approval, a speech window must fit within the account's remaining 120 minutes for the observed UTC day

All devices of an account share its organization's day, which resets at midnight
UTC. Every window requests at least one millisecond. An ordinary window must fit
within the time remaining from the daily 120 minutes. A deployment with durable
reservations counts a full window at admission, enforcing the daily cap across
simultaneous sessions. Read-only Workers check the recorded day once per window
and count usage after the window ends. Concurrent windows can see the same
remaining minutes. A Worker that terminates before recording a window can leave
it uncounted.

An active direct complimentary compute grant exempts its account from the cap.
Recorded complimentary windows count toward the same day if the grant is
revoked. Every window still checks funding and has a deadline.

```quint
pure val realtimeSpeechPerDay: Millis = 120 * millisPerMinute
pure def utcDayStart(dayNow: Millis): Millis = (dayNow / millisPerDay) * millisPerDay
pure def realtimeSpeechResetsAt(dayNow: Millis): Millis = utcDayStart(dayNow) + millisPerDay
pure def realtimeSpeechAvailable(speechUsed: Millis): Millis = if (speechUsed >= realtimeSpeechPerDay) 0 else realtimeSpeechPerDay - speechUsed
pure def realtimeSpeechAdmits(speechUsed: Millis, speechRequested: Millis, complimentaryCompute: bool): bool =
  speechRequested >= 1 and (complimentaryCompute or speechRequested <= realtimeSpeechAvailable(speechUsed))
pure def lawLessUseNeverRefusesMore(speechUsed: Millis, speechUsedBefore: Millis, speechRequested: Millis, complimentaryCompute: bool): bool =
  (speechUsedBefore <= speechUsed and realtimeSpeechAdmits(speechUsed, speechRequested, complimentaryCompute)) implies
    realtimeSpeechAdmits(speechUsedBefore, speechRequested, complimentaryCompute)
pure def lawOrdinaryUseCannotCrossTheDailyCap(speechUsed: Millis, speechRequested: Millis): bool =
  (speechUsed >= 0 and realtimeSpeechAdmits(speechUsed, speechRequested, false)) implies speechUsed + speechRequested <= realtimeSpeechPerDay
pure def lawAComplimentaryRequestHasNoDailyCap(speechUsed: Millis, speechRequested: Millis): bool =
  speechRequested > 0 implies realtimeSpeechAdmits(speechUsed, speechRequested, true)
pure def lawResetIsTheNextMidnight(dayNow: Millis): bool = dayNow >= 0 implies (dayNow < realtimeSpeechResetsAt(dayNow) and realtimeSpeechResetsAt(dayNow) <= dayNow + millisPerDay and realtimeSpeechResetsAt(dayNow) % millisPerDay == 0)
pure val dayNowValues = Set(0, 1, 86399999, 86400000, 86400001)
pure val speechUsedValues = Set(0, 7140000, 7199999, 7200000, 7260000)
pure val speechUsedBeforeValues = Set(0, 7140000, 7200000)
pure val speechRequestedValues = Set(1, 60000)
```

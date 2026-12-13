import Model
noncomputable section
open MeasureTheory Set Vortices
open Filter
open scoped Topology ContDiff

private theorem dp {f : Plane → ℝ} {p : Plane} (hf : ContDiffAt ℝ 2 f p) (w : Plane) :
    DifferentiableAt ℝ (pd w f) p :=
  ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const w)

private theorem mixed {f : Plane → ℝ} {p : Plane} (hf : ContDiffAt ℝ 2 f p) :
    dx (dy f) p = dy (dx f) p := by
  have hd := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  unfold dx dy pd
  rw [(hd.clm_apply (hasFDerivAt_const ey p)).fderiv,
      (hd.clm_apply (hasFDerivAt_const ex p)).fderiv]
  simpa using hf.isSymmSndFDerivAt (by simp) ex ey

private theorem dj {u v a : Plane → ℝ} {p : Plane} (hu : ContDiffAt ℝ 2 u p)
    (hv : ContDiffAt ℝ 2 v p) (ha : ContDiffAt ℝ 2 a p) (w t : Plane) :
    pd w (fun x => u x * (pd t v x - a x * u x) - v x * (pd t u x + a x * v x)) p =
    u p * (pd w (pd t v) p - (a p * pd w u p + u p * pd w a p)) +
    (pd t v p - a p * u p) * pd w u p -
    (v p * (pd w (pd t u) p + (a p * pd w v p + v p * pd w a p)) +
    (pd t u p + a p * v p) * pd w v p) := by
  have du := hu.differentiableAt (by norm_num)
  have dv := hv.differentiableAt (by norm_num)
  have da := ha.differentiableAt (by norm_num)
  have eu := dp hu t
  have ev := dp hv t
  unfold pd at *
  have hd := (du.hasFDerivAt.mul (ev.hasFDerivAt.sub (da.hasFDerivAt.mul du.hasFDerivAt))).sub
    (dv.hasFDerivAt.mul (eu.hasFDerivAt.add (da.hasFDerivAt.mul dv.hasFDerivAt)))
  simpa only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, sub_apply,
    add_apply, smul_apply, smul_eq_mul] using!
    congrArg (fun L : Plane →L[ℝ] ℝ => L w) hd.fderiv

theorem bogomolny_identity (F : Field) (p : Plane) (hF : TwiceAt F p) (s : ℝ)
    (hs : s = 1 ∨ s = -1) :
    density F p = squareDensity F s p + s * magnetic F p + s * curlCurrent F p := by
  obtain ⟨ha, hb, hu, hv⟩ := hF
  unfold density squareDensity kinetic curlCurrent current₁ current₂ d₁im d₂im d₁re d₂re magnetic q dx dy
  rw [dj hu hv hb ex ey, dj hu hv ha ey ex, show pd ex (pd ey F.u) p = _ from mixed hu,
    show pd ex (pd ey F.v) p = _ from mixed hv]
  unfold dy dx
  rcases hs with rfl | rfl <;> ring

private theorem compactInt {X : Type} [TopologicalSpace X] [MeasureSpace X]
    [BorelSpace X] [IsFiniteMeasureOnCompacts (volume : Measure X)]
    {f : X → ℝ} {S : Set X} (hf : Continuous f) (hc : IsCompact S) (hm : MeasurableSet S) :
    Integrable f (volume.restrict S) := by
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hc.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const C).mono' hf.aestronglyMeasurable ((ae_restrict_mem hm).mono hC)

private def prim (a : ℝ) (f : ℝ → ℝ) (x : ℝ) := ∫ t in Ioc a x, f t

private theorem intSeg {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    Integrable f (volume.restrict (Ioc a b)) := by
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact compactInt hf isCompact_Icc measurableSet_Icc

private theorem prim_sub {f : ℝ → ℝ} (hf : Continuous f) {a x y : ℝ} (hx : a ≤ x) (hy : x ≤ y) :
    prim a f y - prim a f x = ∫ t in Ioc x y, f t := by
  unfold prim
  rw [← Ioc_union_Ioc_eq_Ioc hx hy, Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc, integral_add_measure (intSeg hf a x) (intSeg hf x y)]
  ring

private theorem slope_bounds {f : ℝ → ℝ} (hf : Continuous f) {a x y l u : ℝ}
    (hx : a ≤ x) (hy : x < y) (hb : ∀ t ∈ Ioc x y, l ≤ f t ∧ f t ≤ u) :
    l ≤ slope (prim a f) x y ∧ slope (prim a f) x y ≤ u := by
  have hc (c : ℝ) : (∫ _ : ℝ in Ioc x y, c) = c * (y - x) := by
    rw [integral_const, Measure.real, Measure.restrict_apply_univ, ← Measure.real,
      Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hy.le), smul_eq_mul, mul_comm]
  rw [slope_def_field, prim_sub hf hx hy.le, le_div_iff₀ (sub_pos.mpr hy),
    div_le_iff₀ (sub_pos.mpr hy), ← hc, ← hc]
  exact ⟨integral_mono_ae (intSeg continuous_const x y) (intSeg hf x y)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => (hb t ht).1),
    integral_mono_ae (intSeg hf x y) (intSeg continuous_const x y)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => (hb t ht).2)⟩

private theorem prim_deriv {f : ℝ → ℝ} (hf : Continuous f) {a x : ℝ} (hx : a < x) :
    HasDerivAt (prim a f) (f x) x := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε he
  obtain ⟨δ, hd, hδ⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := x)) (ε/2) (by positivity)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx),
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hd)] with y hy hay hxy
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hxy
  have hb (t : ℝ) (ht : -δ < t - x ∧ t - x < δ) : f x - ε/2 ≤ f t ∧ f t ≤ f x + ε/2 := by
    have ht' := hδ (x := t) (by rwa [Real.dist_eq, abs_lt])
    rw [Real.dist_eq, abs_lt] at ht'
    constructor <;> linarith
  have hs : f x - ε/2 ≤ slope (prim a f) x y ∧ slope (prim a f) x y ≤ f x + ε/2 := by
    rcases lt_or_gt_of_ne (show y ≠ x from hy) with h | h
    · rw [slope_comm]
      apply slope_bounds hf (le_of_lt hay) h
      intro t ht
      exact hb t (by obtain ⟨h₁,h₂⟩ := ht; constructor <;> linarith)
    · apply slope_bounds hf hx.le h
      intro t ht
      exact hb t (by obtain ⟨h₁,h₂⟩ := ht; constructor <;> linarith)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private theorem deriv_inc {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, ∃ d : ℝ, HasDerivAt f d x ∧ 0 < d) : f a ≤ f b := by
  by_contra! h
  have ha := (hf a (left_mem_Icc.mpr hab.le)).mono (show Ioi a ∩ Iio b ⊆ Icc a b from
    fun _ hx => ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
  unfold ContinuousWithinAt at ha
  rw [inter_comm, nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hab))] at ha
  have he : ∀ᶠ c in 𝓝[>] a, a < c ∧ c < b ∧ f b < f c :=
    Eventually.and self_mem_nhdsWithin (Eventually.and (mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds hab)) (ha (Ioi_mem_nhds h)))
  obtain ⟨c, hc, hc', hfc⟩ := he.exists
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (le_of_lt hc'))
    (hf.mono (Icc_subset_Icc (le_of_lt hc) le_rfl))
  have hxb : x < b := lt_of_le_of_ne hx.2 fun he => by
    subst x
    exact (not_le.mpr hfc) (hm (left_mem_Icc.mpr (le_of_lt hc')))
  obtain ⟨d, hd', hp⟩ := hd x ⟨lt_of_lt_of_le hc hx.1,hxb⟩
  have hs : ∀ᶠ y in 𝓝[>] x, x < y ∧ y < b ∧ 0 < slope f x y :=
    Eventually.and self_mem_nhdsWithin (Eventually.and (mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds hxb)) ((hd'.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x)) (Ioi_mem_nhds hp)))
  obtain ⟨y, hy, hyb, hsy⟩ := hs.exists
  change 0 < slope f x y at hsy
  rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hy), zero_mul, sub_pos] at hsy
  exact hsy.not_ge (hm ⟨hx.1.trans (le_of_lt hy), le_of_lt hyb⟩)

private theorem step_le {f : ℝ → ℝ} {a b K : ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, ∃ d : ℝ, HasDerivAt f d x ∧ d ≤ K) : f b - f a ≤ K * (b-a) := by
  apply le_of_forall_pos_le_add
  intro ε he
  let L := K + ε / (b-a)
  have h := deriv_inc hab ((continuousOn_const (c := L) |>.mul (continuousOn_id' _)).sub hf) (by
    intro x hx
    obtain ⟨d, hd', hle⟩ := hd x hx
    refine ⟨_, ((hasDerivAt_id' x).const_mul L).sub hd', ?_⟩
    dsimp [L]
    linarith [div_pos he (sub_pos.mpr hab)])
  change L*b - f b ≥ L*a - f a at h
  have heq : L * (b-a) = K * (b-a) + ε := by
    unfold L
    rw [add_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
  linarith

private theorem step_abs {f : ℝ → ℝ} {a b K : ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, ∃ d : ℝ, HasDerivAt f d x ∧ |d| ≤ K) : |f b - f a| ≤ K * (b-a) := by
  rw [abs_le]
  constructor
  · have h := step_le (K := K) hab hf.neg (by
      intro x hx
      obtain ⟨d, h, hd'⟩ := hd x hx
      exact ⟨_, h.neg, (neg_le_abs d).trans hd'⟩)
    simp only [Pi.neg_apply] at h
    linarith
  · exact step_le hab hf (fun x hx => by
      obtain ⟨d,h,hd'⟩ := hd x hx
      exact ⟨_,h,(le_abs_self d).trans hd'⟩)

private theorem ftc {f g : ℝ → ℝ} (hg : Continuous g) (hf : ∀ x, HasDerivAt f (g x) x)
    {a b : ℝ} (hab : a ≤ b) : (∫ t in Icc a b, g t) = f b - f a := by
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rcases hab.eq_or_lt with rfl | h
  · simp
  have hd (x : ℝ) (hx : a ≤ x) := (prim_deriv hg (show a-1 < x by linarith)).fun_sub (hf x)
  have hs := step_abs (K := 0) (f := fun x => prim (a-1) g x - f x) h
    (fun x hx => (hd x hx.1).continuousAt.continuousWithinAt)
    (fun x hx => ⟨_, hd x hx.1.le, by simp⟩)
  rw [zero_mul, abs_nonpos_iff] at hs
  rw [← prim_sub hg (show a-1 ≤ a by linarith) hab]
  linarith

private def disk (r : ℝ) : Set Plane := {p | p.1^2 + p.2^2 ≤ r^2}
private def edge (r x : ℝ) := Real.sqrt (r^2-x^2)
private def coords (rev : Bool) (x y : ℝ) : Plane := if rev then (y,x) else (x,y)

private theorem disk_closed (r : ℝ) : IsClosed (disk r) :=
  isClosed_le (by fun_prop) continuous_const

private theorem disk_compact {r : ℝ} (hr : 0 ≤ r) : IsCompact (disk r) := by
  apply (isCompact_Icc (a := (-r,-r)) (b := (r,r))).of_isClosed_subset (disk_closed r)
  intro p hp
  change p.1^2 + p.2^2 ≤ r^2 at hp
  exact ⟨⟨by nlinarith [sq_nonneg p.2], by nlinarith [sq_nonneg p.1]⟩,
    ⟨by nlinarith [sq_nonneg p.2], by nlinarith [sq_nonneg p.1]⟩⟩

private theorem slice_mem (rev : Bool) {r : ℝ} (hr : 0 ≤ r) (x y : ℝ) :
    coords rev x y ∈ disk r ↔ x ∈ Icc (-r) r ∧ y ∈ Icc (-edge r x) (edge r x) := by
  have eq : coords rev x y ∈ disk r ↔ x^2 + y^2 ≤ r^2 := by
    cases rev <;> simp [coords,disk,add_comm]
  rw [eq, mem_Icc, mem_Icc, ← abs_le, ← abs_le, ← sq_le_sq₀ (abs_nonneg x) hr,
    sq_abs, edge, ← sq_le_sq₀ (abs_nonneg y) (Real.sqrt_nonneg _), sq_abs]
  by_cases h : x^2 ≤ r^2
  · rw [Real.sq_sqrt (by linarith), and_iff_right h]
    constructor <;> intro hh <;> linarith
  · simp only [h, false_and, iff_false]
    nlinarith [sq_nonneg y]

private def row (rev : Bool) (r : ℝ) (g : Plane → ENNReal) (x : ℝ) :=
  ∫⁻ y, (disk r).indicator g (coords rev x y)

private theorem rows (rev : Bool) {r : ℝ} (hr : 0 ≤ r) {g : Plane → ENNReal} (hg : Measurable g) :
    Measurable (row rev r g) ∧
    (∫⁻ p in disk r, g p) = ∫⁻ x in Icc (-r) r, row rev r g x := by
  have hm := hg.indicator (disk_closed r).measurableSet
  have he : (Icc (-r) r).indicator (row rev r g) = row rev r g := by
    ext x
    by_cases hx : x ∈ Icc (-r) r
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      have hn (y : ℝ) : coords rev x y ∉ disk r := fun hy => hx ((slice_mem rev hr x y).mp hy).1
      simp [row, hn]
  rw [← lintegral_indicator measurableSet_Icc, he, ← lintegral_indicator (disk_closed r).measurableSet,
    Measure.volume_eq_prod ℝ ℝ]
  cases rev
  · exact ⟨hm.lintegral_prod_right', lintegral_prod _ hm.aemeasurable⟩
  · exact ⟨hm.lintegral_prod_left', lintegral_prod_symm _ hm.aemeasurable⟩

private theorem disk_rows (rev : Bool) {r : ℝ} (hr : 0 ≤ r) {g : Plane → ℝ} (hg : Continuous g) :
    (∫ p in disk r, g p) = ∫ x in Icc (-r) r, ∫ y in Icc (-edge r x) (edge r x), g (coords rev x y) := by
  have hi := compactInt hg (disk_compact hr) (disk_closed r).measurableSet
  have part (f : Plane → ℝ) (hf : Continuous f) (hfi : Integrable f (volume.restrict (disk r))) :
      let v := row rev r (fun p => ENNReal.ofReal (f p))
      Integrable (fun x => (v x).toReal) (volume.restrict (Icc (-r) r)) ∧
      (∫⁻ p in disk r, ENNReal.ofReal (f p)).toReal = ∫ x in Icc (-r) r, (v x).toReal := by
    obtain ⟨hm,he⟩ := rows rev hr hf.measurable.ennreal_ofReal
    have hn := (lt_of_le_of_lt (lintegral_ofReal_le_lintegral_enorm f) hfi.hasFiniteIntegral).ne
    rw [he] at hn ⊢
    exact ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable hn,
      (integral_toReal hm.aemeasurable (ae_lt_top hm hn)).symm⟩
  obtain ⟨hp, ep⟩ := part g hg hi
  obtain ⟨hn, en⟩ := part (fun p => -g p) hg.neg hi.neg
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi, ep, en, ← integral_sub hp hn]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have hh (v : Plane → ENNReal) : row rev r v x =
      ∫⁻ y in Icc (-edge r x) (edge r x), v (coords rev x y) := by
    rw [← lintegral_indicator measurableSet_Icc]
    unfold row
    congr 1
    ext y
    simp [indicator, slice_mem rev hr, hx]
  have hc : Continuous (fun y => g (coords rev x y)) := by
    cases rev <;> simp only [coords, Bool.false_eq_true, ite_false, ite_true] <;> fun_prop
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part
    (compactInt hc isCompact_Icc measurableSet_Icc), hh, hh]

private theorem pairD {f g : ℝ → ℝ} {x u v : ℝ} (hf : HasDerivAt f u x) (hg : HasDerivAt g v x) :
    HasDerivAt (fun t => (f t,g t)) (u,v) x := by
  simpa using (hf.hasFDerivAt.prodMk hg.hasFDerivAt).hasDerivAt

private def axis (rev : Bool) := if rev then ex else ey
private def side (rev : Bool) (r : ℝ) (f : Plane → ℝ) (s x : ℝ) := f (coords rev x (s * edge r x))
private def arc (rev : Bool) (r : ℝ) (f : Plane → ℝ) (s : ℝ) := prim (-r-1) (side rev r f s)

private theorem side_cont (rev : Bool) (r s : ℝ) {f : Plane → ℝ} (hf : Continuous f) :
    Continuous (side rev r f s) := by
  unfold side coords edge
  cases rev <;> simp <;> fun_prop

private theorem arc_diff (rev : Bool) {r : ℝ} (hr : 0 ≤ r) {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) :
    (∫ p in disk r, pd (axis rev) f p) =
      (arc rev r f 1 r - arc rev r f 1 (-r)) - (arc rev r f (-1) r - arc rev r f (-1) (-r)) := by
  have hc : Continuous (pd (axis rev) f) := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have he (s : ℝ) : arc rev r f s r - arc rev r f s (-r) = ∫ x in Icc (-r) r, side rev r f s x := by
    rw [arc, prim_sub (side_cont rev r s hf.continuous) (by linarith) (by linarith),
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rw [disk_rows rev hr hc, he, he, ← integral_sub
    (compactInt (side_cont rev r 1 hf.continuous) isCompact_Icc measurableSet_Icc)
    (compactInt (side_cont rev r (-1) hf.continuous) isCompact_Icc measurableSet_Icc)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  have hd (y : ℝ) : HasDerivAt (coords rev x) (axis rev) y := by
    cases rev
    · exact pairD (hasDerivAt_const y x) (hasDerivAt_id' y)
    · exact pairD (hasDerivAt_id' y) (hasDerivAt_const y x)
  have hh (y : ℝ) := ((hf.differentiable one_ne_zero) (coords rev x y)).hasFDerivAt.comp_hasDerivAt y (hd y)
  simpa [side, Function.comp_def, pd] using ftc (hc.comp (show Continuous (coords rev x) from
    continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt)) hh
    (show -edge r x ≤ edge r x from neg_le_self (Real.sqrt_nonneg _))

open Real

private def tang (f g : Plane → ℝ) (p : Plane) := f p * (-p.2) + g p * p.1

private theorem circle_sq (r t : ℝ) : (circle r t).1^2 + (circle r t).2^2 = r^2 := by
  simp only [circle, mul_pow]
  nlinarith [congrArg (fun z => r^2*z) (sin_sq_add_cos_sq t)]

private theorem circle_rad {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : radius (circle r t) = r := by
  rw [radius, circle_sq, sqrt_sq hr]

private theorem circleD (r t : ℝ) : HasDerivAt (circle r) (-(circle r t).2,(circle r t).1) t := by
  simpa [circle, mul_neg] using! pairD ((Real.hasDerivAt_cos t).const_mul r)
    ((Real.hasDerivAt_sin t).const_mul r)

private def turn (f g : Plane → ℝ) (r sx sy : ℝ) (H : ℝ → ℝ) (t : ℝ) :=
  arc false r f sy (circle r t).1 + arc true r g sx (circle r t).2 - H t

private theorem quadrant {f g : Plane → ℝ} {r K : ℝ} {H D : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hr : 0 ≤ r) (hd : ∀ t, HasDerivAt H (D t) t)
    (hb : ∀ t ∈ Ioo 0 (2*π), |tang f g (circle r t) - D t| ≤ K)
    {a b sx sy : ℝ} (ha : 0 ≤ a) (hb' : b ≤ 2*π) (hab : a < b)
    (hx : ∀ t ∈ Icc a b, (circle r t).1 = sx * |(circle r t).1|)
    (hy : ∀ t ∈ Icc a b, (circle r t).2 = sy * |(circle r t).2|) :
    |turn f g r sx sy H b - turn f g r sx sy H a| ≤ K * (b-a) := by
  have der (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt (turn f g r sx sy H)
      (tang f g (circle r t) - D t) t := by
    have eq := circle_sq r t
    have h₁ : -r-1 < (circle r t).1 := by nlinarith [sq_nonneg (circle r t).2]
    have h₂ : -r-1 < (circle r t).2 := by nlinarith [sq_nonneg (circle r t).1]
    have dx' : HasDerivAt (fun u => (circle r u).1) (-(circle r t).2) t := by
      simpa [circle] using (Real.hasDerivAt_cos t).const_mul r
    have dy' : HasDerivAt (fun u => (circle r u).2) (circle r t).1 t :=
      (Real.hasDerivAt_sin t).const_mul r
    have fx : side false r f sy (circle r t).1 = f (circle r t) := by
      unfold side edge
      rw [show r^2 - (circle r t).1^2 = (circle r t).2^2 by linarith, sqrt_sq_eq_abs, ← hy t ht]
      rfl
    have gy : side true r g sx (circle r t).2 = g (circle r t) := by
      unfold side edge
      rw [show r^2 - (circle r t).2^2 = (circle r t).1^2 by linarith, sqrt_sq_eq_abs, ← hx t ht]
      rfl
    have hh := (((prim_deriv (side_cont false r sy hf) h₁).comp t dx').fun_add
      ((prim_deriv (side_cont true r sx hg) h₂).comp t dy')).fun_sub (hd t)
    rw [fx,gy] at hh
    exact hh
  exact step_abs hab (fun t ht => (der t ht).continuousAt.continuousWithinAt)
    (fun t ht => ⟨_, der t (Ioo_subset_Icc_self ht), hb t ⟨ha.trans_lt ht.1, ht.2.trans_le hb'⟩⟩)

private theorem cont_pd {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (w : Plane) :
    Continuous (pd w f) := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem green {f g : Plane → ℝ} {r K : ℝ} {H D : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (hr : 0 ≤ r) (hd : ∀ t, HasDerivAt H (D t) t)
    (hb : ∀ t ∈ Ioo 0 (2*π), |tang f g (circle r t) - D t| ≤ K) :
    |(∫ p in disk r, dx g p - dy f p) - (H (2*π) - H 0)| ≤ K * (2*π) := by
  have hp := Real.pi_pos
  have xp (t : ℝ) (ht : t ∈ Icc 0 (π/2)) : (circle r t).1 = 1 * |(circle r t).1| := by
    simp only [circle, one_mul, abs_of_nonneg (mul_nonneg hr (cos_nonneg_of_mem_Icc ⟨by linarith [ht.1],ht.2⟩))]
  have xn (t : ℝ) (ht : t ∈ Icc (π/2) (π+π/2)) : (circle r t).1 = -1 * |(circle r t).1| := by
    simp only [circle, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hr (cos_nonpos_of_pi_div_two_le_of_le ht.1 ht.2))]
    ring
  have xp' (t : ℝ) (ht : t ∈ Icc (π+π/2) (2*π)) : (circle r t).1 = 1 * |(circle r t).1| := by
    have h := cos_nonneg_of_mem_Icc (show t-2*π ∈ Icc (-(π/2)) (π/2) by
      constructor <;> linarith [ht.1,ht.2])
    rw [cos_sub_two_pi] at h
    simp only [circle, one_mul, abs_of_nonneg (mul_nonneg hr h)]
  have yp (t : ℝ) (ht : t ∈ Icc 0 π) : (circle r t).2 = 1 * |(circle r t).2| := by
    simp only [circle, one_mul, abs_of_nonneg (mul_nonneg hr (sin_nonneg_of_mem_Icc ht))]
  have yn (t : ℝ) (ht : t ∈ Icc π (2*π)) : (circle r t).2 = -1 * |(circle r t).2| := by
    have h := sin_nonpos_of_nonpos_of_neg_pi_le (show t-2*π ≤ 0 by linarith [ht.2]) (by linarith [ht.1])
    rw [sin_sub_two_pi] at h
    simp only [circle, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hr h)]
    ring
  have quad := @quadrant f g r K H D hf.continuous hg.continuous hr hd hb
  have h₁ := abs_le.mp (quad (a := 0) (b := π/2) le_rfl (by linarith) (by linarith) xp
    (fun t ht => yp t ⟨ht.1,by linarith [ht.2]⟩))
  have h₂ := abs_le.mp (quad (a := π/2) (b := π) (by linarith) (by linarith) (by linarith)
    (fun t ht => xn t ⟨ht.1,by linarith [ht.2]⟩) (fun t ht => yp t ⟨by linarith [ht.1], ht.2⟩))
  have h₃ := abs_le.mp (quad (a := π) (b := π+π/2) (by linarith) (by linarith) (by linarith)
    (fun t ht => xn t ⟨by linarith [ht.1],ht.2⟩) (fun t ht => yn t ⟨ht.1,by linarith [ht.2]⟩))
  have h₄ := abs_le.mp (quad (a := π+π/2) (b := 2*π) (by linarith) le_rfl (by linarith) xp'
    (fun t ht => yn t ⟨by linarith [ht.1],ht.2⟩))
  simp [turn, circle, Real.sin_add, Real.cos_add] at h₁ h₂ h₃ h₄
  have hi {u : Plane → ℝ} (hu : ContDiff ℝ 1 u) (w : Plane) :=
    compactInt (cont_pd hu w) (disk_compact hr) (disk_closed r).measurableSet
  rw [dx, dy, integral_sub (hi hg ex) (hi hf ey)]
  change |(∫ p in disk r, pd (axis true) g p) - (∫ p in disk r, pd (axis false) f p) - _| ≤ _
  rw [arc_diff true hr hg, arc_diff false hr hf, abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

private theorem circle_chain {f : Plane → ℝ} (hf : Differentiable ℝ f) (r t : ℝ) :
    HasDerivAt (fun u => f (circle r u)) (tang (dx f) (dy f) (circle r t)) t := by
  have hh := (hf (circle r t)).hasFDerivAt.comp_hasDerivAt t (circleD r t)
  have he (p : Plane) (L : Plane →L[ℝ] ℝ) : L (-p.2,p.1) = L ex * (-p.2) + L ey * p.1 := by
    rw [show (-p.2,p.1) = (-p.2) • ex + p.1 • ey by ext <;> simp [ex,ey], map_add,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [he] at hh
  exact hh

private theorem phase_deriv {F : Field} (hf : Smooth F) {r : ℝ} {ρ H D : ℝ → ℝ}
    (hρ : Differentiable ℝ ρ) (hH : ∀ t, HasDerivAt H (D t) t)
    (he : ∀ t ∈ Icc 0 (2*π), phi F (circle r t) = (ρ t : ℂ) *
      Complex.exp (Complex.I * (H t : ℂ))) {t : ℝ} (ht : t ∈ Ioo 0 (2*π)) :
    tang (current₁ F) (current₂ F) (circle r t) =
      q F (circle r t) * (D t - tang F.a₁ F.a₂ (circle r t)) := by
  have eq (x : ℝ) (hx : x ∈ Icc 0 (2*π)) :
      F.u (circle r x) = ρ x * cos (H x) ∧ F.v (circle r x) = ρ x * sin (H x) := by
    have e := he x hx
    rw [mul_comm Complex.I] at e
    constructor
    · simpa [phi,Complex.exp_ofReal_mul_I_re] using congrArg Complex.re e
    · simpa [phi,Complex.exp_ofReal_mul_I_im] using congrArg Complex.im e
  have hne : ∀ᶠ x in 𝓝 t, x ∈ Icc 0 (2*π) := Icc_mem_nhds ht.1 ht.2
  have hu := (circle_chain (hf.2.2.1.differentiable (by simp)) r t).unique
    (((hρ t).hasDerivAt.fun_mul (hH t).cos).congr_of_eventuallyEq
      (hne.mono (fun x hx => (eq x hx).1)))
  have hv := (circle_chain (hf.2.2.2.differentiable (by simp)) r t).unique
    (((hρ t).hasDerivAt.fun_mul (hH t).sin).congr_of_eventuallyEq
      (hne.mono (fun x hx => (eq x hx).2)))
  obtain ⟨eu,ev⟩ := eq t (Ioo_subset_Icc_self ht)
  unfold tang current₁ current₂ d₁re d₁im d₂re d₂im q
  rw [eu,ev]
  unfold tang at hu hv
  linear_combination ρ t * cos (H t) * hv - ρ t * sin (H t) * hu

private theorem curr_sq (F : Field) (p : Plane) :
    tang (current₁ F) (current₂ F) p ^ 2 ≤ (p.1^2+p.2^2) * (q F p * kinetic F p) := by
  have h : current₁ F p ^ 2 + current₂ F p ^ 2 ≤ q F p * kinetic F p := by
    unfold current₁ current₂ kinetic q
    linear_combination sq_nonneg (F.u p * d₁re F p + F.v p * d₁im F p) +
      sq_nonneg (F.u p * d₂re F p + F.v p * d₂im F p)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ p.1^2 + p.2^2))
  unfold tang
  linear_combination sq_nonneg (p.1 * current₁ F p + p.2 * current₂ F p)

private theorem boundary {F : Field} {N : ℤ} (hf : Admissible F N) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r in atTop, 0 < r ∧ ∀ t : ℝ,
      1/4 ≤ q F (circle r t) ∧ |tang (current₁ F) (current₂ F) (circle r t)| ≤ C/r := by
  obtain ⟨C,R,hC,_,hc⟩ := hf.2.2.2.2.2
  obtain ⟨S,hS,hs⟩ := hf.2.2.2.2.1 (1/2) (by norm_num)
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop R,eventually_ge_atTop S] with r hr hr'
  have hp := hS.trans_le hr'
  refine ⟨hp,fun t => ?_⟩
  have hn := abs_lt.mp (hs (circle r t) (by rwa [circle_rad hp.le]))
  have hq : q F (circle r t) = ‖phi F (circle r t)‖^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [phi, q, pow_two]
  have hl : 1/4 ≤ q F (circle r t) := by rw [hq]; nlinarith
  have hu : q F (circle r t) ≤ 4 := by rw [hq]; nlinarith [norm_nonneg (phi F (circle r t))]
  have hd := hc (circle r t) (by rwa [circle_rad hp.le])
  rw [circle_rad hp.le] at hd
  have hk : 0 ≤ kinetic F (circle r t) := by unfold kinetic; positivity
  have hsq := pow_le_pow_left₀ (sqrt_nonneg _) hd 2
  rw [sq_sqrt hk] at hsq
  refine ⟨hl,?_⟩
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs]
  have hj := curr_sq F (circle r t)
  rw [circle_sq] at hj
  refine hj.trans ((mul_le_mul_of_nonneg_left (mul_le_mul hu hsq hk (by norm_num))
    (sq_nonneg r)).trans ?_)
  exact le_of_eq (by field_simp; ring)

private theorem disk_mono {g : Plane → ℝ} (hg : AEMeasurable g volume) :
    Tendsto (fun n : ℕ => ∫⁻ p in disk n, ENNReal.ofReal (g p)) atTop
      (𝓝 (∫⁻ p, ENNReal.ofReal (g p))) := by
    let v (n : ℕ) := (disk n).indicator (fun p => ENNReal.ofReal (g p))
    have hm (n : ℕ) : AEMeasurable (v n) volume :=
      hg.ennreal_ofReal.indicator (disk_closed n).measurableSet
    have mono (p : Plane) : Monotone (fun n => v n p) := by
      intro m n hmn
      by_cases hh : p ∈ disk m
      · have hh' : p ∈ disk n := le_trans (show p.1^2+p.2^2 ≤ (m:ℝ)^2 from hh)
          (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hmn) 2)
        simp [v,hh,hh']
      · simp [v,hh]
    have lim (p : Plane) : Tendsto (fun n => v n p) atTop (𝓝 (ENNReal.ofReal (g p))) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (radius p))] with n hn
      have h : p ∈ disk n := (Real.sqrt_le_iff.mp hn).2
      simp [v,h]
    have h := lintegral_tendsto_of_tendsto_of_monotone hm (Eventually.of_forall mono) (Eventually.of_forall lim)
    simpa only [v,lintegral_indicator (disk_closed _).measurableSet] using h

private theorem disk_limit {f : Plane → ℝ} (hf : Integrable f) :
    Tendsto (fun n : ℕ => ∫ p in disk n, f p) atTop (𝓝 (∫ p, f p)) := by
  have aux (g : Plane → ℝ) (hg : Integrable g) :
      Tendsto (fun n : ℕ => (∫⁻ p in disk n, ENNReal.ofReal (g p)).toReal) atTop
        (𝓝 (∫⁻ p, ENNReal.ofReal (g p)).toReal) := by
    have hn := (lt_of_le_of_lt (lintegral_ofReal_le_lintegral_enorm g) hg.hasFiniteIntegral).ne
    exact (ENNReal.tendsto_toReal hn).comp (disk_mono hg.aemeasurable)
  simp only [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf.restrict,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
  exact (aux f hf).sub (aux _ hf.neg)

private theorem decay_limit {u : ℝ → ℝ} {L C : ℝ}
    (h : ∀ᶠ r in atTop, |u r - L| ≤ C / r * (2*π)) :
    Tendsto (fun n : ℕ => u n) atTop (𝓝 L) := by
  apply Tendsto.comp (g := u) _ tendsto_natCast_atTop_atTop
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun r : ℝ => C / r * (2*π)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := C)).div_atTop
      (show Tendsto (fun r : ℝ => r) atTop atTop from tendsto_id)).mul_const (2*π)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => norm_nonneg _) (by simpa only [Real.norm_eq_abs] using h)

theorem flux_quantization (F : Field) (N : ℤ) (hF : Admissible F N) :
    flux F = 2 * Real.pi * (N : ℝ) := by
  obtain ⟨C,hC,hb⟩ := boundary hF
  obtain ⟨R,_,hR⟩ := hF.2.2.2.1
  refine tendsto_nhds_unique (disk_limit hF.2.2.1)
    (decay_limit (u := fun r => ∫ p in disk r, magnetic F p) (C := 4*C) ?_)
  filter_upwards [hb,eventually_ge_atTop R] with r hr hr'
  obtain ⟨ρ,α,hρ,hα,ha,_,he⟩ := hR r hr'
  let H (t : ℝ) := (N:ℝ)*t + α t
  let D (t : ℝ) := (N:ℝ)*1 + deriv α t
  have hd (t : ℝ) : HasDerivAt H (D t) t :=
    ((hasDerivAt_id' t).const_mul (N:ℝ)).fun_add ((hα.differentiable (by simp) t).hasDerivAt)
  have hphase (t : ℝ) := phase_deriv hF.1 (hρ.differentiable (by simp)) hd (r := r) (t := t) (by
    intro t ht
    simpa [H] using he t ht)
  have hh := green (hF.1.1.of_le (by simp)) (hF.1.2.1.of_le (by simp)) hr.1.le hd
    (K := 4*C/r) (by
      intro t ht
      obtain ⟨hl,hu⟩ := hr.2 t
      rw [hphase t ht, abs_mul, abs_of_nonneg (show 0 ≤ q F (circle r t) by linarith), abs_sub_comm] at hu
      rw [show 4*C/r = 4*(C/r) by ring]
      nlinarith [mul_le_mul_of_nonneg_right hl (abs_nonneg (tang F.a₁ F.a₂ (circle r t) - D t))])
  rw [show H (2*π) - H 0 = 2*π*(N:ℝ) by unfold H; rw [ha]; ring] at hh
  exact hh

private theorem smooth_pd {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (w : Plane) :
    ContDiff ℝ ∞ (pd w f) := (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem smooth_current {F : Field} (hf : Smooth F) :
    ContDiff ℝ ∞ (current₁ F) ∧ ContDiff ℝ ∞ (current₂ F) := by
  obtain ⟨ha,hb',hu,hv⟩ := hf
  have h₁ : ContDiff ℝ ∞ (current₁ F) :=
    (hu.mul ((smooth_pd hv ex).sub (ha.mul hu))).sub (hv.mul ((smooth_pd hu ex).add (ha.mul hv)))
  have h₂ : ContDiff ℝ ∞ (current₂ F) :=
    (hu.mul ((smooth_pd hv ey).sub (hb'.mul hu))).sub (hv.mul ((smooth_pd hu ey).add (hb'.mul hv)))
  exact ⟨h₁,h₂⟩

private theorem curl_limit {F : Field} {N : ℤ} (hf : Admissible F N) :
    Tendsto (fun n : ℕ => ∫ p in disk n, curlCurrent F p) atTop (𝓝 0) := by
  obtain ⟨C,_,hb⟩ := boundary hf
  obtain ⟨h₁,h₂⟩ := smooth_current hf.1
  apply decay_limit (u := fun r => ∫ p in disk r, curlCurrent F p) (C := C)
  filter_upwards [hb] with r hr
  simpa only [sub_zero, curlCurrent] using green (h₁.of_le (by simp)) (h₂.of_le (by simp))
    hr.1.le (fun t => hasDerivAt_const t (0:ℝ)) (K := C/r)
    (fun t _ => by simpa using (hr.2 t).2)

private theorem orient (N : ℤ) : orientation N = 1 ∨ orientation N = -1 := by
  unfold orientation
  split <;> simp

private theorem square_nn (F : Field) (s : ℝ) (p : Plane) : 0 ≤ squareDensity F s p := by
  unfold squareDensity
  positivity

private theorem square_cont {F : Field} (hf : Smooth F) (s : ℝ) : Continuous (squareDensity F s) := by
  obtain ⟨ha,hb,hu,hv⟩ := hf
  have hu' := hu.continuous
  have hv' := hv.continuous
  have ha' := ha.continuous
  have hb' := hb.continuous
  have cu := (smooth_pd hu ex).continuous
  have cv := (smooth_pd hv ex).continuous
  have du := (smooth_pd hu ey).continuous
  have dv := (smooth_pd hv ey).continuous
  have ca := (smooth_pd ha ey).continuous
  have cb := (smooth_pd hb ex).continuous
  unfold squareDensity d₁re d₁im d₂re d₂im q magnetic dx dy
  fun_prop

private theorem square_int {F : Field} {N : ℤ} (hf : Admissible F N) :
    Integrable (squareDensity F (orientation N)) := by
  apply (hf.2.1.const_mul 2).mono' (square_cont hf.1 _).aestronglyMeasurable
  refine Eventually.of_forall fun p => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (square_nn _ _ _)]
  unfold density kinetic squareDensity
  rcases orient N with h | h <;> rw [h]
  · linear_combination sq_nonneg (d₁re F p + d₂im F p) + sq_nonneg (d₁im F p - d₂re F p) +
      sq_nonneg (magnetic F p + (1-q F p)) / 2
  · linear_combination sq_nonneg (d₁re F p - d₂im F p) + sq_nonneg (d₁im F p + d₂re F p) +
      sq_nonneg (magnetic F p - (1-q F p)) / 2

private theorem energy_split {F : Field} {N : ℤ} (hf : Admissible F N) :
    energy F = (∫ p, squareDensity F (orientation N) p) + 2 * π * |(N : ℝ)| := by
  let s := orientation N
  have hi := square_int hf
  have hm := hf.2.2.1.const_mul s
  have he (p : Plane) := bogomolny_identity F p
    ⟨(hf.1.1.of_le (by simp)).contDiffAt, (hf.1.2.1.of_le (by simp)).contDiffAt,
      (hf.1.2.2.1.of_le (by simp)).contDiffAt,(hf.1.2.2.2.of_le (by simp)).contDiffAt⟩ s (orient N)
  have hc : Integrable (fun p => s * curlCurrent F p) := by
    apply (hf.2.1.sub (hi.add hm)).congr
    refine Eventually.of_forall fun p => ?_
    change density F p - (squareDensity F s p + s * magnetic F p) = _
    rw [he]; ring
  have hd (n : ℕ) : (∫ p in disk n, density F p) =
      (∫ p in disk n, squareDensity F s p) + s * (∫ p in disk n, magnetic F p) +
      s * (∫ p in disk n, curlCurrent F p) := by
    simp_rw [he]
    have hs : Integrable (fun p => squareDensity F s p + s * magnetic F p) := hi.add hm
    rw [integral_add hs.restrict hc.restrict,
      integral_add hi.restrict hm.restrict, integral_const_mul, integral_const_mul]
  have lim := ((disk_limit hi).add ((disk_limit hf.2.2.1).const_mul s)).add
    ((curl_limit hf).const_mul s)
  have eq := tendsto_nhds_unique (disk_limit hf.2.1) (lim.congr' (Eventually.of_forall fun n => (hd n).symm))
  change energy F = (∫ p, squareDensity F (orientation N) p) + s * flux F + s * 0 at eq
  rw [eq, flux_quantization F N hf, mul_zero, add_zero]
  dsimp [s,orientation]
  split
  · rename_i h
    rw [abs_of_nonneg (by exact_mod_cast h : 0 ≤ (N:ℝ))]; ring
  · rename_i h
    rw [abs_of_neg (by exact_mod_cast not_le.mp h : (N:ℝ) < 0)]; ring

theorem energy_bound (F : Field) (N : ℤ) (hF : Admissible F N) :
    2 * Real.pi * |(N : ℝ)| ≤ energy F := by
  rw [energy_split hF]
  exact le_add_of_nonneg_left (integral_nonneg (square_nn _ _))

theorem saturation_iff (F : Field) (N : ℤ) (hF : Admissible F N) :
    energy F = 2 * Real.pi * |(N : ℝ)| ↔ FirstOrder F (orientation N) := by
  have hn : 0 ≤ᵐ[volume] squareDensity F (orientation N) := Eventually.of_forall (square_nn _ _)
  rw [energy_split hF, add_eq_right, integral_eq_zero_iff_of_nonneg_ae hn (square_int hF),
    (square_cont hF.1 _).ae_eq_iff_eq volume continuous_zero]
  constructor
  · intro he p
    have hp := congrFun he p
    simp only [squareDensity, Pi.zero_apply] at hp
    have aux (x y z : ℝ) (hh : x^2 + y^2 + z^2/2 = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
      have hx := sq_nonneg x
      have hy := sq_nonneg y
      have hz := sq_nonneg z
      exact ⟨sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp (by linarith),
        sq_eq_zero_iff.mp (by linarith)⟩
    obtain ⟨hu,hv,hb⟩ := aux _ _ _ hp
    exact ⟨hu,hv,sub_eq_zero.mp hb⟩
  · intro he
    funext p
    obtain ⟨hu,hv,hb⟩ := he p
    simp [squareDensity,hu,hv,hb]

namespace Radial

private def av (n : ℕ) (f : ℝ → ℝ) (x : ℝ) := ∫ t in Icc (0:ℝ) 1, t^n * f (t*x)

private theorem ui {f : ℝ → ℝ} (h : ContinuousOn f (Icc 0 1)) :
    Integrable f (volume.restrict (Icc (0:ℝ) 1)) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  have : IsFiniteMeasure (volume.restrict (Icc (0:ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  classical
  apply (integrable_const C).mono' _ ((ae_restrict_mem measurableSet_Icc).mono hC)
  apply (h.measurable_piecewise (continuousOn_const (c := (0:ℝ))) measurableSet_Icc).aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  simp [ht]

private theorem unit_bound {f : ℝ → ℝ} {C : ℝ} (hi : Integrable f (volume.restrict (Icc (0:ℝ) 1)))
    (hb : ∀ t ∈ Icc (0:ℝ) 1, |f t| ≤ C) : |∫ t in Icc (0:ℝ) 1, f t| ≤ C := by
  have he (c : ℝ) : (∫ _ : ℝ in Icc 0 1, c) = c := by
    rw [integral_const, Measure.real, Measure.restrict_apply_univ, ← Measure.real, volume_real_Icc]
    norm_num
  rw [abs_le]
  constructor
  · exact (he (-C)).symm.le.trans (integral_mono_ae (ui continuousOn_const) hi
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht => (abs_le.mp (hb t ht)).1))
  · exact (integral_mono_ae hi (ui continuousOn_const)
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht => (abs_le.mp (hb t ht)).2)).trans (he C).le

private theorem av_bound {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {C x : ℝ}
    (hb : ∀ y : ℝ, |y| ≤ |x| → |f y - g y| ≤ C) : |av 0 f x - av 0 g x| ≤ C := by
  simp only [av,pow_zero,one_mul]
  have hi (u : ℝ → ℝ) (hu : Continuous u) := ui (show ContinuousOn (fun t => u (t*x)) (Icc 0 1) by fun_prop)
  rw [← integral_sub (hi f hf) (hi g hg)]
  refine unit_bound ((hi f hf).sub (hi g hg)) fun t ht => hb _ ?_
  rw [abs_mul,abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (abs_nonneg _) ht.2

private theorem av_cont {f : ℝ → ℝ} (hf : Continuous f) : Continuous (av 0 f) := by
  rw [Metric.continuous_iff]
  intro x ε he
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc (a := -(|x|+1)) (b := |x|+1) |>.uniformContinuousOn_of_continuous hf.continuousOn)
    (ε/2) (by positivity)
  refine ⟨min δ 1,by positivity,fun y hy => ?_⟩
  rw [Real.dist_eq,lt_min_iff] at hy
  rw [Real.dist_eq]
  apply lt_of_le_of_lt _ (half_lt_self he)
  simp only [av,pow_zero,one_mul]
  have hi (u : ℝ) := ui (show ContinuousOn (fun t => f (t*u)) (Icc 0 1) by fun_prop)
  rw [← integral_sub (hi y) (hi x)]
  refine unit_bound ((hi y).sub (hi x)) fun t ht => ?_
  have hm (z : ℝ) : |t*z| ≤ |z| := by
    rw [abs_mul,abs_of_nonneg ht.1]; exact mul_le_of_le_one_left (abs_nonneg _) ht.2
  rw [← Real.dist_eq]
  apply (hδ _ (abs_le.mp ((hm y).trans (by linarith [abs_sub_abs_le_abs_sub y x]))) _
    (abs_le.mp ((hm x).trans (by linarith))) (by rw [Real.dist_eq, ← mul_sub]; exact (hm _).trans_lt hy.1)).le

private theorem txmem {a x t : ℝ} (ha : a < 0) (hx : a < x) (ht : t ∈ Icc (0:ℝ) 1) : a < t*x := by
  rcases le_total 0 x with h | h
  · exact ha.trans_le (mul_nonneg ht.1 h)
  · nlinarith [ht.2]

private theorem av_int {a : ℝ} (ha : a < 0) {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi a))
    (n : ℕ) {x : ℝ} (hx : a < x) : Integrable (fun t => t^n * f (t*x)) (volume.restrict (Icc (0:ℝ) 1)) :=
  ui ((continuousOn_id.pow n).mul (hf.comp (continuousOn_id.mul continuousOn_const)
    (fun _ ht => txmem ha hx ht)))

private theorem av_regular {a : ℝ} (ha : a < 0) {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi a))
    (n : ℕ) : ContinuousOn (av n f) (Ioi a) := by
  intro x hx
  change a < x at hx
  apply ContinuousAt.continuousWithinAt
  rw [Metric.continuousAt_iff]
  intro ε he
  let b := (a + min x 0)/2
  have hb : a < b := by unfold b; linarith [lt_min hx ha]
  have hb' : b < x := by unfold b; linarith [min_le_left x 0]
  have hb0 : b < 0 := by unfold b; linarith [min_le_right x (0:ℝ)]
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := b) (b := |x|+1)).uniformContinuousOn_of_continuous
      (hf.mono (fun _ ht => hb.trans_le ht.1))) (ε/2) (by positivity)
  refine ⟨min δ (min (x-b) 1),by positivity,fun y hy => ?_⟩
  simp only [Real.dist_eq,lt_min_iff] at hy
  have hby : b < y := by linarith [(abs_lt.mp hy.2.1).1]
  have hi := av_int ha hf n (hb.trans hby)
  have hj := av_int ha hf n hx
  rw [Real.dist_eq,av,av,← integral_sub hi hj]
  apply lt_of_le_of_lt _ (half_lt_self he)
  refine unit_bound (hi.sub hj) fun t ht => ?_
  have hm (z : ℝ) : |t*z| ≤ |z| := by
    rw [abs_mul,abs_of_nonneg ht.1]; exact mul_le_of_le_one_left (abs_nonneg _) ht.2
  have hh := hδ (t*y) ⟨(txmem hb0 hby ht).le, (le_abs_self _).trans ((hm y).trans
    (by linarith [abs_sub_abs_le_abs_sub y x]))⟩ (t*x) ⟨(txmem hb0 hb' ht).le,
    (le_abs_self _).trans ((hm x).trans (by linarith))⟩
    (by rw [Real.dist_eq,← mul_sub]; exact (hm _).trans_lt hy.1)
  rw [← mul_sub,abs_mul,abs_of_nonneg (pow_nonneg ht.1 n)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ht.1 ht.2)).trans
    (by rw [← Real.dist_eq]; exact hh.le)

private theorem step_dist {f : ℝ → ℝ} {x y K : ℝ}
    (hd : ∀ z : ℝ, |z-x| ≤ |y-x| → ∃ d, HasDerivAt f d z ∧ |d| ≤ K) :
    |f y - f x| ≤ K * |y-x| := by
  have aux (a b : ℝ) (h : a < b) (he : ∀ z ∈ Icc a b, |z-x| ≤ |y-x|) :
      |f b - f a| ≤ K * (b-a) := by
    apply step_abs h
    · intro z hz
      obtain ⟨_,hh,_⟩ := hd z (he z hz)
      exact hh.continuousAt.continuousWithinAt
    · exact fun z hz => hd z (he z (Ioo_subset_Icc_self hz))
  rcases lt_trichotomy x y with h|h|h
  · rw [abs_of_pos (sub_pos.mpr h)]
    apply aux x y h
    intro z hz
    rw [abs_of_nonneg (sub_nonneg.mpr hz.1),abs_of_pos (sub_pos.mpr h)]
    linarith [hz.2]
  · simp [h]
  · rw [abs_sub_comm, abs_of_neg (sub_neg.mpr h),neg_sub]
    apply aux y x h
    intro z hz
    rw [abs_of_nonpos (sub_nonpos.mpr hz.2),abs_of_neg (sub_neg.mpr h)]
    linarith [hz.1]

private theorem av_deriv {a : ℝ} (ha : a < 0) {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f (Ioi a))
    (hc : ContinuousOn (deriv f) (Ioi a)) (n : ℕ) {x : ℝ} (hx : a < x) :
    HasDerivAt (av n f) (av (n+1) (deriv f) x) x := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε he
  let b := (a + min x 0)/2
  have hb : a < b := by unfold b; linarith [lt_min hx ha]
  have hb' : b < x := by unfold b; linarith [min_le_left x 0]
  have hb0 : b < 0 := by unfold b; linarith [min_le_right x (0:ℝ)]
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := b) (b := |x|+1)).uniformContinuousOn_of_continuous
      (hc.mono (fun _ ht => hb.trans_le ht.1))) (ε/2) (by positivity)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds x (show 0 < min δ (min (x-b) 1) by positivity))] with y hy hy'
  simp only [Metric.mem_ball,Real.dist_eq,lt_min_iff] at hy'
  have hby : b < y := by linarith [(abs_lt.mp hy'.2.1).1]
  have hi := av_int ha hf.continuousOn n (hb.trans hby)
  have hj := av_int ha hf.continuousOn n hx
  have hk := av_int ha hc (n+1) hx
  rw [Real.dist_eq,slope_def_field,av,av,av,← integral_sub hi hj,← integral_div]
  have hil : Integrable (fun t => (t^n * f (t*y) - t^n * f (t*x))/(y-x))
      (volume.restrict (Icc (0:ℝ) 1)) := (hi.sub hj).div_const _
  rw [← integral_sub hil hk]
  apply lt_of_le_of_lt _ (half_lt_self he)
  refine unit_bound (hil.sub hk) fun t ht => ?_
  let L := t^(n+1) * deriv f (t*x)
  let G (z : ℝ) := t^n * f (t*z) - L*z
  have hh : |G y - G x| ≤ ε/2 * |y-x| := by
    apply step_dist
    intro z hz
    have hz' : b < z := by linarith [(abs_le.mp hz).1]
    have hm (w : ℝ) : |t*w| ≤ |w| := by
      rw [abs_mul,abs_of_nonneg ht.1]; exact mul_le_of_le_one_left (abs_nonneg _) ht.2
    have hs := hδ (t*z) ⟨(txmem hb0 hz' ht).le, (le_abs_self _).trans ((hm z).trans
      (by linarith [abs_sub_abs_le_abs_sub z x]))⟩ (t*x) ⟨(txmem hb0 hb' ht).le,
      (le_abs_self _).trans ((hm x).trans (by linarith))⟩
      (by rw [Real.dist_eq,← mul_sub]; exact ((hm _).trans hz).trans_lt hy'.1)
    have df := (hf.differentiableAt (Ioi_mem_nhds (hb.trans (txmem hb0 hz' ht)))).hasDerivAt
    refine ⟨_, ((df.comp z ((hasDerivAt_id' z).const_mul t)).const_mul (t^n)).fun_sub
      ((hasDerivAt_id' z).const_mul L),?_⟩
    change |t^n * (deriv f (t*z) * (t*1)) - L*1| ≤ _
    rw [show t^n * (deriv f (t*z) * (t*1)) - L*1 = t^(n+1)*(deriv f (t*z)-deriv f (t*x)) by
      unfold L; ring, abs_mul, abs_of_nonneg (pow_nonneg ht.1 _)]
    rw [Real.dist_eq] at hs
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ht.1 ht.2)).trans hs.le
  have hne := sub_ne_zero.mpr (show y ≠ x from hy)
  change |(t^n*f (t*y)-t^n*f (t*x))/(y-x)-L| ≤ _
  rw [div_sub' hne, abs_div, div_le_iff₀ (abs_pos.mpr hne)]
  convert hh using 2
  unfold G
  ring

private theorem av_smooth {a : ℝ} (ha : a < 0) (k n : ℕ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (Ioi a)) : ContDiffOn ℝ k (av n f) (Ioi a) := by
  induction k generalizing f n with
  | zero => simpa only [Nat.cast_zero,contDiffOn_zero] using av_regular ha hf.continuousOn n
  | succ k ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi] at hf ⊢
    have hd (x : ℝ) (hx : x ∈ Ioi a) := av_deriv ha hf.1 hf.2.2.continuousOn n hx
    exact ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, by simp,
      (ih (n+1) hf.2.2).congr fun x hx => (hd x hx).deriv⟩

private def ant (f : ℝ → ℝ) (x : ℝ) := if 0 ≤ x then prim 0 f x else -prim x f 0

private theorem ant_zero (f : ℝ → ℝ) : ant f 0 = 0 := by simp [ant,prim]

private theorem antD {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) : HasDerivAt (ant f) (f x) x := by
  let a := min x 0 - 1
  have hx : a < x := by unfold a; linarith [min_le_left x (0:ℝ)]
  have ha : a ≤ 0 := by unfold a; linarith [min_le_right x (0:ℝ)]
  apply ((prim_deriv hf hx).sub_const (prim a f 0)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  unfold ant
  split
  · rename_i h
    exact (prim_sub hf ha h).symm
  · rename_i h
    rw [← neg_sub, prim_sub hf (le_of_lt hy) (le_of_not_ge h)]
    rfl

private theorem ant_av {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) : ant f x = x * av 0 f x := by
  have hd (t : ℝ) := (antD hf (t*x)).comp t ((hasDerivAt_id' t).mul_const x)
  have hh := ftc (g := fun t => f (t*x) * (1*x)) (by fun_prop) hd zero_le_one
  simpa [av,integral_mul_const,integral_const_mul,Function.comp_def,ant_zero,mul_comm] using hh.symm

private def clip (x u : ℝ) := max (-2) (min 2 (x * exp (2*u)))
private def src (u : ℝ → ℝ) (x : ℝ) := (clip x (u x) - 1)/4
private def op (b : ℝ) (u : ℝ → ℝ) (x : ℝ) := b + ant (av 0 (src u)) x
private def wt (x : ℝ) := exp (2*|x|)

private theorem clip_lip_pos {x : ℝ} (hx : 0 ≤ x) {u v : ℝ} (hu : u ≤ v) :
    |min 2 (x*exp (2*v)) - min 2 (x*exp (2*u))| ≤ 4 * |v-u| := by
  have hm := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (show 2*u ≤ 2*v by linarith)) hx
  rw [abs_of_nonneg (sub_nonneg.mpr (min_le_min_left 2 hm)), abs_of_nonneg (sub_nonneg.mpr hu)]
  have hh : x*exp (2*v) * (2*(u-v)+1) ≤ x*exp (2*u) := by
    refine (mul_le_mul_of_nonneg_left (add_one_le_exp (2*(u-v))) (by positivity : 0 ≤ x*exp (2*v))).trans ?_
    rw [mul_assoc,← exp_add,show 2*v+2*(u-v) = 2*u by ring]
  rcases le_total (x*exp (2*v)) 2 with h|h
  · rw [min_eq_right h,min_eq_right (hm.trans h)]
    nlinarith
  rw [min_eq_left h,sub_le_iff_le_add,← sub_le_iff_le_add',le_min_iff]
  constructor
  · linarith
  · by_cases hp : 0 ≤ 2*(u-v)+1
    · nlinarith
    · linarith [show 0 ≤ x*exp (2*u) by positivity]

private theorem clip_lip (x u v : ℝ) : |clip x u - clip x v| ≤ 4 * |u-v| := by
  have aux (z : ℝ) (hz : 0 ≤ z) : |min 2 (z*exp (2*u)) - min 2 (z*exp (2*v))| ≤ 4 * |u-v| := by
    rcases le_total v u with h|h
    · exact clip_lip_pos hz h
    rw [abs_sub_comm,abs_sub_comm u v]
    exact clip_lip_pos hz h
  rcases le_total 0 x with hx|hx
  · have he (w : ℝ) : clip x w = min 2 (x*exp (2*w)) := max_eq_right (le_min (by norm_num)
      (by linarith [mul_nonneg hx (exp_pos (2*w)).le]))
    rw [he,he]; exact aux x hx
  · have he (w : ℝ) : clip x w = -min 2 (-x*exp (2*w)) := by
      rw [clip,min_eq_right (by linarith [mul_nonpos_of_nonpos_of_nonneg hx (exp_pos (2*w)).le]), neg_mul]
      cases le_total 2 (-(x*exp (2*w))) <;> simp only [min_def,max_def] <;> split_ifs <;> linarith
    rw [he,he,neg_sub_neg,abs_sub_comm]
    exact aux (-x) (by linarith)

private theorem src_cont {u : ℝ → ℝ} (hu : Continuous u) : Continuous (src u) := by
  unfold src clip
  fun_prop

private theorem opD (b : ℝ) {u : ℝ → ℝ} (hu : Continuous u) (x : ℝ) :
    HasDerivAt (op b u) (av 0 (src u) x) x := (antD (av_cont (src_cont hu)) x).const_add b

private theorem op_cont (b : ℝ) {u : ℝ → ℝ} (hu : Continuous u) : Continuous (op b u) :=
  continuous_iff_continuousAt.mpr fun x => (opD b hu x).continuousAt

private theorem op_zero (b : ℝ) (u : ℝ → ℝ) : op b u 0 = b := by simp [op,ant_zero]

private theorem weighted {f d : ℝ → ℝ} {C : ℝ} (hc : 0 ≤ C) (hd : ∀ x, HasDerivAt f (d x) x)
    (hb : ∀ x, |d x| ≤ C * wt x) (x : ℝ) : |f x - f 0| ≤ C/2 * wt x := by
  have aux (g e : ℝ → ℝ) (hg : ∀ t, HasDerivAt g (e t) t) (he : ∀ t, |e t| ≤ C * wt t)
      (s y : ℝ) (hs : |s|=1) (hy : 0 ≤ y) : g (s*y) - g 0 ≤ C/2 * exp (2*y) := by
    let G (t : ℝ) := g (s*t) - C/2 * exp (2*t)
    have hG (t : ℝ) : HasDerivAt G (e (s*t)*s - C*exp (2*t)) t := by
      convert ((hg (s*t)).comp t ((hasDerivAt_id' t).const_mul s)).fun_sub
        (((hasDerivAt_id' t).const_mul (2:ℝ)).exp.const_mul (C/2)) using 1
      · rfl
      ring
    rcases hy.eq_or_lt with h|h
    · subst y; simp; positivity
    have hh := step_le (K := 0) (f := G) h (fun t _ => (hG t).continuousAt.continuousWithinAt) (by
      intro t ht
      refine ⟨_,hG t,sub_nonpos.mpr ((le_abs_self _).trans ?_)⟩
      rw [abs_mul,hs,mul_one]
      simpa [wt,abs_mul,hs,abs_of_pos ht.1] using he (s*t))
    simp [G] at hh
    linarith
  obtain ⟨s,hs,hx⟩ : ∃ s : ℝ, |s| = 1 ∧ s * |x| = x := by
    rcases le_total 0 x with h|h
    · exact ⟨1,abs_one,by simp [abs_of_nonneg h]⟩
    · exact ⟨-1,by simp,by simp [abs_of_nonpos h]⟩
  have h₁ := aux f d hd hb s |x| hs (abs_nonneg _)
  have h₂ := aux (-f) (-d) (fun t => (hd t).neg) (fun t => by simpa using hb t) s |x| hs (abs_nonneg _)
  rw [hx] at h₁ h₂
  simp only [Pi.neg_apply] at h₂
  exact abs_le.mpr ⟨by unfold wt; linarith,h₁⟩

private theorem wt_one (x : ℝ) : 1 ≤ wt x := Real.one_le_exp (by positivity)

private theorem op_est {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) {C : ℝ}
    (hc : 0 ≤ C) (h : ∀ x, |u x-v x| ≤ C*wt x) (b c x : ℝ) :
    |op b u x - op c v x| ≤ |b-c| + C/2*wt x := by
  have hh := weighted hc (fun t => (opD b hu t).fun_sub (opD c hv t)) (by
    intro t
    apply av_bound (src_cont hu) (src_cont hv)
    intro y hy
    have hw : wt y ≤ wt t := exp_le_exp.mpr (by linarith)
    unfold src
    rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith [clip_lip y (u y) (v y), h y, mul_le_mul_of_nonneg_left hw hc]) x
  rw [op_zero,op_zero] at hh
  linarith [abs_sub_le (op b u x - op c v x) (b-c) 0, show |(b-c)-0| = |b-c| by simp,
    show |(op b u x - op c v x)-0| = |op b u x - op c v x| by simp]

private theorem op_bd {u : ℝ → ℝ} (hu : Continuous u) (x : ℝ) : |av 0 (src u) x| ≤ 1 := by
  simp only [av,pow_zero,one_mul]
  apply unit_bound (ui ((src_cont hu).comp_continuousOn (by fun_prop)))
  intro t _
  have hh (z : ℝ) : -2 ≤ clip z (u z) ∧ clip z (u z) ≤ 2 :=
    ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  change |src u (t*x)| ≤ 1
  rw [src,abs_le]
  constructor <;> linarith [hh (t*x)]

private def iter (b : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => b
  | n+1 => op b (iter b n)

private theorem iter_cont (b : ℝ) (n : ℕ) : Continuous (iter b n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact op_cont b ih

private theorem iter_est (b x : ℝ) (n : ℕ) : dist (iter b n x) (iter b (n+1) x) ≤ wt x * (1/2)^n := by
  rw [Real.dist_eq]
  induction n generalizing x with
  | zero =>
    have hh := weighted (C := 1) zero_le_one (opD b (continuous_const (y := b)))
      (fun t => (op_bd continuous_const t).trans (by simpa using wt_one t)) x
    rw [op_zero] at hh
    rw [iter,iter,iter,abs_sub_comm,pow_zero,mul_one]
    linarith [wt_one x]
  | succ n ih =>
    have hh := op_est (iter_cont b n) (iter_cont b (n+1)) (C := (1/2)^n) (by positivity)
      (fun t => by rw [mul_comm]; exact ih t) b b x
    rw [sub_self,abs_zero,zero_add] at hh
    exact hh.trans (le_of_eq (by ring))

private theorem iter_lim (b x : ℝ) : ∃ y, Tendsto (fun n => iter b n x) atTop (𝓝 y) :=
  cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1/2) (wt x) (by norm_num) (iter_est b x))

private def sol (b x : ℝ) := (iter_lim b x).choose

private theorem sol_lim (b x : ℝ) : Tendsto (fun n => iter b n x) atTop (𝓝 (sol b x)) :=
  (iter_lim b x).choose_spec

private theorem sol_est (b x : ℝ) (n : ℕ) : dist (iter b n x) (sol b x) ≤ 2*(1/2)^n * wt x := by
  refine (dist_le_of_le_geometric_of_tendsto (1/2) (wt x) (by norm_num) (iter_est b x)
    (sol_lim b x) n).trans (le_of_eq ?_)
  ring

private theorem geo (C : ℝ) : Tendsto (fun n : ℕ => 2*(1/2)^n * C) atTop (𝓝 0) := by
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul 2).mul_const C

private theorem sol_cont (b : ℝ) : Continuous (sol b) := by
  have ht : TendstoLocallyUniformly (iter b) (sol b) atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hk
    obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (f := wt) (by unfold wt; fun_prop)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε he
    filter_upwards [(geo C).eventually (gt_mem_nhds he)] with n hn
    intro x hx
    rw [dist_comm]
    exact ((sol_est b x n).trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      (by simpa using hC x hx)) (by positivity))).trans_lt hn
  exact ht.continuous (Eventually.of_forall (iter_cont b)).frequently

private theorem sol_fixed (b : ℝ) : sol b = op b (sol b) := by
  funext x
  have hn := (sol_lim b x).comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique hn
  rw [tendsto_iff_dist_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (geo (wt x)) (fun _ => dist_nonneg)
  intro n
  have h := op_est (iter_cont b n) (sol_cont b) (C := 2*(1/2)^n) (by positivity)
    (fun t => by simpa [Real.dist_eq] using sol_est b t n) b b x
  rw [sub_self,abs_zero,zero_add] at h
  dsimp only [Function.comp_apply]
  rw [Real.dist_eq]
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ (1/2:ℝ)^n by positivity])
    (by linarith [wt_one x]))

private theorem sol_param (b c x : ℝ) : |sol b x - sol c x| ≤ 2*|b-c| * wt x := by
  have hi (n : ℕ) (t : ℝ) : |iter b n t - iter c n t| ≤ 2*|b-c| * wt t := by
    induction n generalizing t with
    | zero => simp only [iter]; nlinarith [wt_one t,abs_nonneg (b-c)]
    | succ n ih =>
      exact (op_est (iter_cont b n) (iter_cont c n) (by positivity) ih b c t).trans (by
        nlinarith [wt_one t,abs_nonneg (b-c)])
  exact le_of_tendsto ((sol_lim b x).sub (sol_lim c x)).abs (Eventually.of_forall fun n => hi n x)

private theorem param_cont (x : ℝ) : Continuous (fun b => sol b x) := by
  rw [Metric.continuous_iff]
  intro b ε he
  have hp : 0 < wt x := by linarith [wt_one x]
  refine ⟨ε/(2*wt x),by positivity,fun c hc => ?_⟩
  rw [Real.dist_eq,lt_div_iff₀ (by positivity)] at hc
  rw [Real.dist_eq]
  linarith [sol_param c b x]

private def Q (b x : ℝ) := x * exp (2*sol b x)
private def A (b x : ℝ) := -2 * ant (src (sol b)) x

private theorem solD (b x : ℝ) : HasDerivAt (sol b) (av 0 (src (sol b)) x) x := by
  exact (opD b (sol_cont b) x).congr_of_eventuallyEq (Eventually.of_forall (congrFun (sol_fixed b)))

private theorem A_av (b x : ℝ) : A b x = -2 * (x * av 0 (src (sol b)) x) := by
  rw [A, ant_av (src_cont (sol_cont b))]

private theorem AD (b x : ℝ) : HasDerivAt (A b) ((1-clip x (sol b x))/2) x := by
  convert (antD (src_cont (sol_cont b)) x).const_mul (-2:ℝ) using 1
  · rfl
  unfold src; ring

private theorem QD (b x : ℝ) : HasDerivAt (Q b) (exp (2*sol b x)*(1-A b x)) x := by
  convert (hasDerivAt_id' x).fun_mul ((solD b x).const_mul (2:ℝ)).exp using 1
  · rfl
  rw [A_av]; ring

private theorem contA (b : ℝ) : Continuous (A b) := continuous_iff_continuousAt.mpr fun x => (AD b x).continuousAt
private theorem contQ (b : ℝ) : Continuous (Q b) := continuous_iff_continuousAt.mpr fun x => (QD b x).continuousAt

private theorem A_param (x : ℝ) : Continuous (fun b => A b x) := by
  have hav : Continuous (fun b => av 0 (src (sol b)) x) := by
    rw [Metric.continuous_iff]
    intro b ε he
    have hp : 0 < wt x := by linarith [wt_one x]
    refine ⟨ε/(2*wt x),by positivity,fun c hc => ?_⟩
    rw [Real.dist_eq,lt_div_iff₀ (by positivity)] at hc
    rw [Real.dist_eq]
    refine lt_of_le_of_lt (av_bound (src_cont (sol_cont c)) (src_cont (sol_cont b))
      (C := 2*|c-b| * wt x) ?_) (by linarith)
    intro y hy
    have hw : wt y ≤ wt x := exp_le_exp.mpr (by linarith)
    unfold src
    rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith [clip_lip y (sol c y) (sol b y),sol_param c b y,
      mul_le_mul_of_nonneg_left hw (abs_nonneg (c-b))]
  simp_rw [A_av]
  exact continuous_const.mul (continuous_const.mul hav)

private theorem Q_param (x : ℝ) : Continuous (fun b => Q b x) :=
  continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (param_cont x)))

private theorem sol_range (b x : ℝ) (hx : 0 ≤ x) : |sol b x - b| ≤ x := by
  rw [congrFun (sol_fixed b) x,op,add_sub_cancel_left,ant_av (av_cont (src_cont (sol_cont b))),abs_mul,
    abs_of_nonneg hx]
  have h : |av 0 (av 0 (src (sol b))) x| ≤ 1 := by
    rw [av]
    simp only [pow_zero,one_mul]
    have hh := av_cont (src_cont (sol_cont b))
    exact unit_bound (ui (hh.comp_continuousOn (by fun_prop))) (fun t _ => op_bd (sol_cont b) (t*x))
  exact mul_le_of_le_one_right hx h

private theorem step_low {f : ℝ → ℝ} {a b K : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (hd : ∀ x ∈ Ioo a b, ∃ d : ℝ, HasDerivAt f d x ∧ K ≤ d) : K*(b-a) ≤ f b - f a := by
  rcases hab.eq_or_lt with rfl|h
  · simp
  have hh := step_le (K := -K) h hf.neg.continuousOn (by
    intro x hx
    obtain ⟨d,hd',hh⟩ := hd x hx
    exact ⟨_,hd'.neg,neg_le_neg hh⟩)
  simp only [Pi.neg_apply] at hh
  linarith

private def Opp (X Y : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → ∃ d, HasDerivAt X d t ∧ (Y t ≤ 1 → 0 ≤ d) ∧ (1 ≤ Y t → d ≤ 0)

private theorem oppQ (b : ℝ) : Opp (Q b) (A b) := by
  intro t _
  exact ⟨_,QD b t,fun h => mul_nonneg (exp_pos _).le (by linarith),
    fun h => mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith)⟩

private theorem oppA (b : ℝ) : Opp (A b) (Q b) := by
  intro t _
  refine ⟨_,AD b t,?_,?_⟩
  · intro h
    have hh : clip t (sol b t) ≤ 1 := max_le (by norm_num) ((min_le_right _ _).trans h)
    linarith
  · intro h
    have hh : 1 ≤ clip t (sol b t) := le_max_of_le_right (le_min (by norm_num) h)
    linarith

private theorem escape {X Y : ℝ → ℝ} (hc : Continuous X) (hz : X 0 ≤ 1) (ho : Opp X Y)
    {t : ℝ} (ht : 0 ≤ t) (hh : 1 < X t) : ∃ x, 0 ≤ x ∧ 1 < X x ∧ Y x < 1 := by
  obtain ⟨a,⟨ha,hx⟩,hm⟩ := (isCompact_Icc.inter_right (isClosed_le hc (continuous_const (y := 1)))).exists_isGreatest
    (show (Icc 0 t ∩ {x | X x ≤ 1}).Nonempty from ⟨0,⟨le_rfl,ht⟩,hz⟩)
  change X a ≤ 1 at hx
  have hat := lt_of_le_of_ne ha.2 (by rintro rfl; linarith)
  by_contra! h
  have he := step_le (K := 0) hat hc.continuousOn (by
    intro x hx'
    have hp := ha.1.trans hx'.1.le
    have hh' : 1 < X x := lt_of_not_ge fun hn => hx'.1.not_ge (hm ⟨⟨hp,hx'.2.le⟩,hn⟩)
    obtain ⟨_,hd,_,hd'⟩ := ho x hp
    exact ⟨_,hd,hd' (h x hp hh')⟩)
  linarith

private theorem trap {X Y : ℝ → ℝ} (hc : Continuous X) (hc' : Continuous Y) (ho : Opp X Y)
    (ho' : Opp Y X) {a t : ℝ} (ha : 0 ≤ a) (hx : 1 < X a) (hy : Y a < 1) (ht : a ≤ t) : Y t < 1 := by
  by_contra! hn
  let S := {x | X x ≤ 1} ∪ {x | 1 ≤ Y x}
  have hs : IsClosed S := (isClosed_le hc continuous_const).union (isClosed_le continuous_const hc')
  obtain ⟨b,⟨hb,hsb⟩,hm⟩ := (isCompact_Icc.inter_right hs).exists_isLeast
    (show (Icc a t ∩ S).Nonempty from ⟨t,⟨ht,le_rfl⟩,Or.inr hn⟩)
  have hab := lt_of_le_of_ne hb.1 (by rintro rfl; exact hsb.elim hx.not_ge hy.not_ge)
  have hi (x : ℝ) (h : x ∈ Ioo a b) : 1 < X x ∧ Y x < 1 := by
    have hns : x ∉ S := fun h' => h.2.not_ge (hm ⟨⟨h.1.le,h.2.le.trans hb.2⟩,h'⟩)
    exact ⟨lt_of_not_ge (fun hh => hns (Or.inl hh)),lt_of_not_ge (fun hh => hns (Or.inr hh))⟩
  have h₁ := step_low (K := 0) hab.le hc (by
    intro x hg
    obtain ⟨_,hd,hh,_⟩ := ho x (ha.trans hg.1.le)
    exact ⟨_,hd,hh (hi x hg).2.le⟩)
  have h₂ := step_le (K := 0) hab hc'.continuousOn (by
    intro x hg
    obtain ⟨_,hd,_,hh⟩ := ho' x (ha.trans hg.1.le)
    exact ⟨_,hd,hh (hi x hg).1.le⟩)
  exact hsb.elim (not_le.mpr (by linarith : 1 < X b)) (not_le.mpr (by linarith : Y b < 1))

private theorem shoot : ∃ b, ∀ x, 0 ≤ x → Q b x ≤ 1 ∧ A b x ≤ 1 := by
  let U := {b | ∃ x, 0 ≤ x ∧ 1 < Q b x}
  let V := {b | ∃ x, 0 ≤ x ∧ 1 < A b x}
  have hu : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    rintro b ⟨x,hx,hq⟩
    filter_upwards [(Q_param x).continuousAt (Ioi_mem_nhds hq)] with c hc
    exact ⟨x,hx,hc⟩
  have hv : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    rintro b ⟨x,hx,hq⟩
    filter_upwards [(A_param x).continuousAt (Ioi_mem_nhds hq)] with c hc
    exact ⟨x,hx,hc⟩
  have hd : Disjoint U V := by
    rw [disjoint_left]
    rintro b ⟨x,hx,hq⟩ ⟨y,hy,ha⟩
    obtain ⟨s,hs,h₁,h₂⟩ := escape (contQ b) (by simp [Q]) (oppQ b) hx hq
    obtain ⟨t,ht,h₃,h₄⟩ := escape (contA b) (by simp [A,ant_zero]) (oppA b) hy ha
    rcases le_total s t with h|h
    · exact h₃.not_ge (trap (contQ b) (contA b) (oppQ b) (oppA b) hs h₁ h₂ h).le
    · exact h₁.not_ge (trap (contA b) (contQ b) (oppA b) (oppQ b) ht h₃ h₄ h).le
  have hU : (2:ℝ) ∈ U := by
    refine ⟨1,zero_le_one,?_⟩
    rw [Q,one_mul,one_lt_exp_iff]
    linarith [(abs_le.mp (sol_range 2 1 zero_le_one)).1]
  have hV : (-20:ℝ) ∈ V := by
    refine ⟨8,by norm_num,?_⟩
    have hh := step_low (f := A (-20)) (K := 1/4) (show (0:ℝ) ≤ 8 by norm_num) (contA _) (by
      intro x hx
      have h := (abs_le.mp (sol_range (-20) x hx.1.le)).2
      have he : exp (2*sol (-20) x) ≤ 1/16 := by
        rw [← neg_neg (2*sol (-20) x),exp_neg,← one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [add_one_le_exp (-(2*sol (-20) x)),hx.2]
      have hs : clip x (sol (-20) x) ≤ 1/2 := max_le (by norm_num) ((min_le_right _ _).trans
        (by nlinarith [hx.1,hx.2]))
      exact ⟨_,AD _ _,by linarith⟩)
    rw [show A (-20) 0 = 0 by simp [A,ant_zero]] at hh
    linarith
  by_contra! hn
  have hsub : univ ⊆ U ∪ V := by
    intro b _
    obtain ⟨x,hx,hh⟩ := hn b
    by_cases h : Q b x ≤ 1
    · exact Or.inr ⟨x,hx,hh h⟩
    · exact Or.inl ⟨x,hx,not_le.mp h⟩
  rcases isPreconnected_univ.subset_or_subset hu hv hd hsub with h|h
  · exact disjoint_left.mp hd (h (mem_univ _)) hV
  · exact disjoint_left.mp hd hU (h (mem_univ _))

private def Good (b : ℝ) := ∀ x, 0 ≤ x → Q b x ≤ 1 ∧ A b x ≤ 1
private def P (b x : ℝ) := exp (sol b x)
private def B (b x : ℝ) := -2 * av 0 (src (sol b)) x

private theorem QA (b x : ℝ) : Q b x = x * P b x ^ 2 ∧ A b x = x * B b x := by
  constructor
  · rw [Q,P, two_mul, exp_add, sq]
  · rw [A_av,B]; ring

private theorem unclipped {b : ℝ} (hg : Good b) {x : ℝ} (hx : 0 ≤ x) : clip x (sol b x) = Q b x := by
  have hp : 0 ≤ Q b x := mul_nonneg hx (exp_pos _).le
  change max (-2) (min 2 (Q b x)) = _
  rw [min_eq_right (by linarith [(hg x hx).1]),max_eq_right (by linarith)]

private theorem profile_reg {b : ℝ} (hg : Good b) : ∃ a : ℝ, a < 0 ∧
    ContDiffOn ℝ ∞ (P b) (Ioi a) ∧ ContDiffOn ℝ ∞ (B b) (Ioi a) ∧ ContDiffOn ℝ ∞ (A b) (Ioi a) := by
  have hzero : Q b 0 ∈ Ioo (-2) 2 := by simp [Q]
  obtain ⟨a,c,⟨ha,hc⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((contQ b).continuousAt (isOpen_Ioo.mem_nhds hzero))
  have he (x : ℝ) (hx : x ∈ Ioi a) : clip x (sol b x) = Q b x := by
    rcases le_total 0 x with h|h
    · exact unclipped hg h
    have hq : Q b x ∈ Ioo (-2) 2 := hsub ⟨hx,h.trans_lt hc⟩
    change max (-2) (min 2 (Q b x)) = _
    rw [min_eq_right hq.2.le,max_eq_right hq.1.le]
  have hs (n : ℕ) (hu : ContDiffOn ℝ n (sol b) (Ioi a)) : ContDiffOn ℝ n (av 0 (src (sol b))) (Ioi a) := by
    apply av_smooth ha
    have hq : ContDiffOn ℝ n (Q b) (Ioi a) := contDiffOn_id.mul (contDiffOn_const.mul hu).exp
    exact ((hq.sub (contDiffOn_const (c := (1:ℝ)))).div_const 4).congr (fun x hx => by simp [src,he x hx])
  have hu (n : ℕ) : ContDiffOn ℝ n (sol b) (Ioi a) := by
    induction n with
    | zero => rw [Nat.cast_zero,contDiffOn_zero]; exact (sol_cont b).continuousOn
    | succ n ih =>
      rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      exact ⟨fun x _ => (solD b x).differentiableAt.differentiableWithinAt,by simp,
        (hs n ih).congr fun x _ => (solD b x).deriv⟩
  have hp : ContDiffOn ℝ ∞ (P b) (Ioi a) := (contDiffOn_infty.mpr hu).exp
  have hb : ContDiffOn ℝ ∞ (B b) (Ioi a) := contDiffOn_const.mul (contDiffOn_infty.mpr fun n => hs n (hu n))
  exact ⟨a,ha,hp,hb,(contDiffOn_id.mul hb).congr fun x _ => (QA b x).2⟩

private theorem PD (b x : ℝ) : HasDerivAt (P b) (-B b x * P b x / 2) x := by
  apply (solD b x).exp.congr_deriv
  unfold B P; ring

private theorem AD' {b : ℝ} (hg : Good b) {x : ℝ} (hx : 0 ≤ x) : HasDerivAt (A b) ((1-Q b x)/2) x := by
  rw [← unclipped hg hx]; exact AD _ _

private theorem monotones {b : ℝ} (hg : Good b) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Q b x ≤ Q b y ∧ A b x ≤ A b y := by
  have aux {X Y : ℝ → ℝ} (hc : Continuous X) (ho : Opp X Y) (hh : ∀ t, 0 ≤ t → Y t ≤ 1) : X x ≤ X y := by
    have h := step_low (K := 0) hxy hc (by
      intro t ht
      have hp := hx.trans ht.1.le
      obtain ⟨_,hd,hl,_⟩ := ho t hp
      exact ⟨_,hd,hl (hh t hp)⟩)
    linarith
  exact ⟨aux (contQ b) (oppQ b) (fun t ht => (hg t ht).2),aux (contA b) (oppA b) (fun t ht => (hg t ht).1)⟩

private theorem decayQ {b : ℝ} (hg : Good b) {x : ℝ} (hx : 0 ≤ x) : x*(1-Q b x) ≤ 2 := by
  have h := step_low (K := (1-Q b x)/2) hx (contA b) (by
    intro t ht
    exact ⟨_,AD' hg ht.1.le,by linarith [(monotones hg ht.1.le ht.2.le).1]⟩)
  rw [show A b 0 = 0 by simp [A,ant_zero]] at h
  linarith [(hg x hx).2]

private theorem decayA {b : ℝ} (hg : Good b) {x : ℝ} (hx : 8 ≤ x) : x*(1-A b x) ≤ 16 := by
  have hp : 0 < x := by linarith
  have h := step_low (K := (1-A b x)/2) (show x/2 ≤ x by linarith) (continuous_const.mul (contQ b))
    (f := fun t => x * Q b t) (by
      intro t ht
      have ht' : 0 ≤ t := by linarith [ht.1]
      have hq : 1/2 ≤ Q b t := by nlinarith [decayQ hg ht', ht.1]
      have hm : 1/2 ≤ x*exp (2*sol b t) := hq.trans (mul_le_mul_of_nonneg_right ht.2.le (exp_pos _).le)
      refine ⟨_, (QD b t).const_mul x, ?_⟩
      rw [← mul_assoc]
      nlinarith [mul_le_mul hm (show 1-A b x ≤ 1-A b t by linarith [(monotones hg ht' ht.2.le).2])
        (show 0 ≤ 1-A b x by linarith [(hg x hp.le).2]) (by positivity)] )
  nlinarith [decayQ hg (show 0 ≤ x/2 by positivity),mul_le_mul_of_nonneg_left (hg x hp.le).1 hp.le]

private theorem limit_one {f : ℝ → ℝ} {C : ℝ} (hf : ∀ x : ℝ, 8 ≤ x → f x ≤ 1 ∧ x*(1-f x) ≤ C) :
    Tendsto f atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := C)).div_atTop (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id))
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (8:ℝ)] with x hx
  obtain ⟨hu,hd⟩ := hf x hx
  rw [Real.norm_eq_abs,abs_of_nonpos (by linarith : f x - 1 ≤ 0),le_div_iff₀ (by linarith)]
  linarith

private theorem limQ {b : ℝ} (hg : Good b) : Tendsto (Q b) atTop (𝓝 1) :=
  limit_one (C := 2) fun x hx => ⟨(hg x (by linarith)).1, decayQ hg (by linarith)⟩

private theorem limA {b : ℝ} (hg : Good b) : Tendsto (A b) atTop (𝓝 1) :=
  limit_one (C := 16) fun x hx => ⟨(hg x (by linarith)).2, decayA hg hx⟩

private def R (p : Plane) := p.1^2 + p.2^2
private def field (b : ℝ) : Field :=
  ⟨fun p => -(p.2 * B b (R p)), fun p => p.1 * B b (R p),
   fun p => p.1 * P b (R p), fun p => p.2 * P b (R p)⟩

private theorem Rnn (p : Plane) : 0 ≤ R p := by unfold R; positivity
private theorem Rsq (p : Plane) : radius p ^ 2 = R p := Real.sq_sqrt (Rnn p)

private theorem field_smooth {b : ℝ} (hg : Good b) : Smooth (field b) := by
  obtain ⟨a,ha,hp,hb,_⟩ := profile_reg hg
  have hr : ContDiff ℝ ∞ R := by unfold R; fun_prop
  have hm (p : Plane) : R p ∈ Ioi a := ha.trans_le (Rnn p)
  have h₁ := hp.comp_contDiff hr hm
  have h₂ := hb.comp_contDiff hr hm
  exact ⟨(contDiff_snd.mul h₂).neg,contDiff_fst.mul h₂,contDiff_fst.mul h₁,contDiff_snd.mul h₁⟩

private theorem field_q (b : ℝ) (p : Plane) : q (field b) p = Q b (R p) := by
  rw [(QA b (R p)).1]
  simp only [q,field,R]; ring

private theorem field_phi (b : ℝ) (p : Plane) : phi (field b) p = (P b (R p) : ℂ) * z p := by
  simp [phi,field,z]; ring

private theorem partials {f : ℝ → ℝ} {d : ℝ} {p : Plane} (hd : HasDerivAt f d (R p)) :
    dx (fun u => u.1*f (R u)) p = f (R p) + p.1*d*(2*p.1) ∧
    dy (fun u => u.1*f (R u)) p = p.1*d*(2*p.2) ∧
    dx (fun u => u.2*f (R u)) p = p.2*d*(2*p.1) ∧
    dy (fun u => u.2*f (R u)) p = f (R p) + p.2*d*(2*p.2) ∧
    dy (fun u => -(u.2*f (R u))) p = -(f (R p) + p.2*d*(2*p.2)) := by
  have hx := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have hy := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  have hr := (hx.pow 2).fun_add (hy.pow 2)
  have hf := hd.comp_hasFDerivAt p hr
  have hu := hx.fun_mul hf
  have hv := hy.fun_mul hf
  unfold dx dy pd
  have eu : fderiv ℝ (fun u : Plane => u.1*f (R u)) p = _ := hu.fderiv
  have ev : fderiv ℝ (fun u : Plane => u.2*f (R u)) p = _ := hv.fderiv
  have en : fderiv ℝ (fun u : Plane => -(u.2*f (R u))) p = _ := hv.neg.fderiv
  rw [eu,ev,en]
  simp [ex,ey,R]; constructor <;> ring_nf
  simp

private theorem cov (b : ℝ) (p : Plane) :
    d₁re (field b) p = P b (R p)*(1-A b (R p)) ∧ d₁im (field b) p = 0 ∧
    d₂re (field b) p = 0 ∧ d₂im (field b) p = P b (R p)*(1-A b (R p)) := by
  obtain ⟨hx,hy,hx',hy',_⟩ := partials (p := p) (PD b (R p))
  simp only [d₁re,d₁im,d₂re,d₂im,field,hx,hy,hx',hy',(QA b (R p)).2]
  unfold R
  constructor <;> [ring;skip]
  constructor <;> [ring;skip]
  constructor <;> ring

private theorem field_mag {b : ℝ} (hg : Good b) (p : Plane) : magnetic (field b) p = 1 - Q b (R p) := by
  obtain ⟨a,ha,_,hb,_⟩ := profile_reg hg
  have hd := ((hb.differentiableOn (by simp)).differentiableAt (Ioi_mem_nhds (ha.trans_le (Rnn p)))).hasDerivAt
  obtain ⟨hx,_,_,_,hy⟩ := partials (p := p) hd
  have he := (AD' hg (Rnn p)).unique (((hasDerivAt_id' (R p)).fun_mul hd).congr_of_eventuallyEq
    (Eventually.of_forall fun x => (QA b x).2))
  simp only [magnetic,field,hx,hy]
  unfold R at *
  linarith

private theorem field_fo {b : ℝ} (hg : Good b) : FirstOrder (field b) 1 := by
  intro p
  obtain ⟨h₁,h₂,h₃,h₄⟩ := cov b p
  simp [h₁,h₂,h₃,h₄,field_mag hg,field_q]

private theorem field_decay {b : ℝ} (hg : Good b) : CovariantDecay (field b) := by
  refine ⟨32,3,by norm_num,by norm_num,fun p hp => ?_⟩
  have hr : 8 ≤ R p := by rw [← Rsq]; nlinarith
  have hpp : 0 < P b (R p) := exp_pos _
  have hu : P b (R p) ≤ 1 := by
    have hh := (hg _ (Rnn p)).1
    rw [(QA _ _).1] at hh
    nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg (P b (R p)))]
  have hh := (hg _ (Rnn p)).2
  obtain ⟨h₁,h₂,h₃,h₄⟩ := cov b p
  rw [Rsq,kinetic,h₁,h₂,h₃,h₄]
  calc
    _ ≤ 2*(1-A b (R p)) := by
      rw [sqrt_le_iff]
      have hle : P b (R p)*(1-A b (R p)) ≤ 1-A b (R p) :=
        mul_le_of_le_one_left (by linarith) hu
      constructor
      · linarith
      · nlinarith [pow_le_pow_left₀ (mul_nonneg hpp.le (by linarith)) hle 2]
    _ ≤ _ := by rw [le_div_iff₀ (by linarith)]; linarith [decayA hg hr]

private theorem mass {f : Plane → ℝ} {L : ℝ} (hc : Continuous f) (hn : ∀ p, 0 ≤ f p)
    (hl : Tendsto (fun n : ℕ => ∫ p in disk n, f p) atTop (𝓝 L)) : Integrable f := by
  have hh (n : ℕ) := ofReal_integral_eq_lintegral_ofReal
    (compactInt hc (disk_compact (Nat.cast_nonneg n)) (disk_closed _).measurableSet)
    (Eventually.of_forall hn)
  have he := tendsto_nhds_unique (disk_mono hc.aemeasurable)
    ((ENNReal.tendsto_ofReal hl).congr' (Eventually.of_forall hh))
  refine ⟨hc.aestronglyMeasurable,?_⟩
  unfold HasFiniteIntegral
  simp_rw [Real.enorm_of_nonneg (hn _)]
  rw [he]; exact ENNReal.ofReal_lt_top

private theorem green_exact {f g : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {k : ℝ → ℝ} (ht : ∀ p, tang f g p = k (R p)) (n : ℕ) :
    (∫ p in disk n, dx g p - dy f p) = k ((n:ℝ)^2) * (2*π) := by
  have h := green (hf.of_le (by simp)) (hg.of_le (by simp)) (Nat.cast_nonneg n)
    (fun t => (hasDerivAt_id' t).const_mul (k ((n:ℝ)^2))) (K := 0) (by
      intro t _
      rw [ht,show R (circle n t) = (n:ℝ)^2 from circle_sq _ _]; simp)
  simpa [abs_nonpos_iff,sub_eq_zero] using h

private theorem field_int {b : ℝ} (hg : Good b) :
    Integrable (density (field b)) ∧ Integrable (magnetic (field b)) := by
  let F := field b
  have hs : Smooth F := field_smooth hg
  obtain ⟨h₁,h₂⟩ := smooth_current hs
  obtain ⟨ha,hb,hu,hv⟩ := hs
  have hm : Continuous (magnetic F) := (smooth_pd hb ex).continuous.sub (smooth_pd ha ey).continuous
  have hj : Continuous (curlCurrent F) := (smooth_pd h₂ ex).continuous.sub (smooth_pd h₁ ey).continuous
  have ht (p : Plane) : tang F.a₁ F.a₂ p = A b (R p) := by
    rw [(QA b (R p)).2]; simp only [F,field,tang,R]; ring
  have ht' (p : Plane) : tang (current₁ F) (current₂ F) p = Q b (R p)*(1-A b (R p)) := by
    obtain ⟨h₃,h₄,h₅,h₆⟩ := cov b p
    simp only [F,tang,current₁,current₂,h₃,h₄,h₅,h₆,(QA b (R p)).1]
    simp only [field,R]; ring
  have he (p : Plane) : density F p = magnetic F p + curlCurrent F p := by
    obtain ⟨h₃,h₄,h₅⟩ := field_fo hg p
    rw [bogomolny_identity F p ⟨(ha.of_le (by simp)).contDiffAt,(hb.of_le (by simp)).contDiffAt,
      (hu.of_le (by simp)).contDiffAt,(hv.of_le (by simp)).contDiffAt⟩ 1 (Or.inl rfl)]
    simp only [F,squareDensity,h₃,h₄,h₅]; ring
  have hn : Tendsto (fun n : ℕ => (n:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ (0:ℕ))).comp tendsto_natCast_atTop_atTop
  have lm : Tendsto (fun n : ℕ => ∫ p in disk n, magnetic F p) atTop (𝓝 (1*(2*π))) :=
    (((limA hg).comp hn).mul_const (2*π)).congr' (Eventually.of_forall fun n => (green_exact ha hb ht n).symm)
  have lj : Tendsto (fun n : ℕ => ∫ p in disk n, curlCurrent F p) atTop (𝓝 (1*(1-1)*(2*π))) :=
    ((((limQ hg).comp hn).mul (tendsto_const_nhds.sub ((limA hg).comp hn))).mul_const (2*π)).congr'
      (Eventually.of_forall fun n => (green_exact h₁ h₂ (k := fun x => Q b x*(1-A b x)) ht' n).symm)
  have him := mass hm (fun p => by dsimp [F]; rw [field_mag hg]; exact sub_nonneg.mpr (hg _ (Rnn p)).1) lm
  refine ⟨mass (f := density F) (L := 1*(2*π) + 1*(1-1)*(2*π)) ?_ ?_ ?_,him⟩
  · rw [show density F = fun p => magnetic F p + curlCurrent F p from funext he]; exact hm.add hj
  · intro p; unfold density kinetic; positivity
  · apply (lm.add lj).congr'
    refine Eventually.of_forall fun n => ?_
    simp_rw [he]
    exact (integral_add him.restrict (compactInt hj (disk_compact (Nat.cast_nonneg n))
      (disk_closed _).measurableSet)).symm

private theorem field_phase (b : ℝ) : PhaseAtInfinity (field b) 1 := by
  refine ⟨1,zero_lt_one,fun r hr => ⟨fun _ => r*P b (r^2),fun _ => 0,contDiff_const,
    contDiff_const,rfl,fun _ _ => mul_pos (zero_lt_one.trans_le hr) (exp_pos _),?_⟩⟩
  intro t _
  rw [field_phi, show R (circle r t) = r^2 from circle_sq _ _]
  simp only [Int.cast_one,Complex.ofReal_one,Complex.ofReal_zero,one_mul,add_zero,
    mul_comm Complex.I (t:ℂ), Complex.exp_mul_I,z,circle,Complex.ofReal_mul,
    Complex.ofReal_cos,Complex.ofReal_sin]
  ring

private theorem field_vacuum {b : ℝ} (hg : Good b) : VacuumLimit (field b) := by
  intro ε he
  have ht : Tendsto (fun x => √(Q b (x^2))) atTop (𝓝 1) := by
    simpa using ((limQ hg).comp (tendsto_pow_atTop (by norm_num : 2 ≠ (0:ℕ)))).sqrt
  obtain ⟨r,hr⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.mp ht) ε he)
  refine ⟨max r 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun p hp => ?_⟩
  have h := hr (radius p) ((le_max_left _ _).trans hp)
  have eq : ‖phi (field b) p‖^2 = Q b (R p) := by
    rw [← field_q,Complex.sq_norm,Complex.normSq_apply]; simp [q,phi,pow_two]
  rw [Rsq,← eq,sqrt_sq (norm_nonneg _),Real.dist_eq] at h
  exact h

private theorem field_radial {b : ℝ} (hg : Good b) : RadialDegreeOne (field b) := by
  obtain ⟨a,ha,hp,_,ha'⟩ := profile_reg hg
  have hs : ContDiff ℝ ∞ (fun r : ℝ => r^2) := by fun_prop
  have hm (r : ℝ) : r^2 ∈ Ioi a := ha.trans_le (sq_nonneg _)
  refine ⟨fun r => r * P b (r^2),fun r => A b (r^2),contDiff_id.mul (hp.comp_contDiff hs hm),
    ha'.comp_contDiff hs hm,by simp,by simp [A,ant_zero],?_,?_,by simp [phi,field],
    by simp [field],by simp [field],?_,?_⟩
  · have ht := ((limQ hg).comp (tendsto_pow_atTop (by norm_num : 2 ≠ (0:ℕ)))).sqrt
    rw [sqrt_one] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    change √(Q b (r^2)) = _
    rw [(QA _ _).1,← mul_pow, sqrt_sq (mul_nonneg hr (show 0 ≤ P b (r^2) from (exp_pos _).le))]
  · exact (limA hg).comp (tendsto_pow_atTop (by norm_num))
  · intro r hr
    have hd := (hasDerivAt_id' r).pow 2
    have df := (hasDerivAt_id' r).fun_mul ((PD b (r^2)).comp (h := fun t => t^2) r hd)
    have da := (AD' hg (sq_nonneg r)).comp (h := fun t => t^2) r hd
    change HasDerivAt (fun t => t * P b (t^2)) _ r at df
    change HasDerivAt (fun t => A b (t^2)) _ r at da
    rw [df.deriv,da.deriv,(QA b (r^2)).1]
    dsimp only [Function.comp_apply]
    rw [(QA b (r^2)).2]
    constructor <;> norm_num <;> field_simp
    ring
  · intro p hp'
    dsimp only
    rw [field_phi,Rsq,(QA b (R p)).2,mul_div_cancel_left₀ _ hp'.ne']
    have hne : R p ≠ 0 := by rw [← Rsq]; positivity
    simp only [field,true_and]
    constructor <;> field_simp

private theorem exists_field : ∃ F : Field, Admissible F 1 ∧ FirstOrder F 1 ∧ RadialDegreeOne F := by
  obtain ⟨b,hg⟩ := shoot
  obtain ⟨hi,hm⟩ := field_int hg
  exact ⟨field b,⟨field_smooth hg,hi,hm,field_phase b,field_vacuum hg,field_decay hg⟩,
    field_fo hg,field_radial hg⟩

end Radial

theorem radial_vortex :
    ∃ F : Field, Admissible F 1 ∧ FirstOrder F 1 ∧
      RadialDegreeOne F ∧ energy F = 2 * Real.pi := by
  obtain ⟨F,hf,ho,hr⟩ := Radial.exists_field
  refine ⟨F,hf,ho,hr,?_⟩
  simpa using (saturation_iff F 1 hf).mpr (by simpa [orientation] using ho)

theorem prescribed_zeros (N : ℕ) (hN : 0 < N) (P : Fin N → Plane) :
    ∃ F : Field, Admissible F (N : ℤ) ∧ FirstOrder F 1 ∧ PrescribedZeros F P ∧
      energy F = 2 * Real.pi * (N : ℝ) ∧
      ∀ G : Field, Admissible G (N : ℤ) → FirstOrder G 1 → PrescribedZeros G P →
        GaugeEquivalent F G := by
  sorry

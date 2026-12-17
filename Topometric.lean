import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Ben Yaacov, Lipschitz functions on topometric spaces, Question 2.10.
The structure is a pure bounded complete metric space. Its full automorphism
group consists of all surjective isometries. We keep its pointwise topology
separate from its uniform metric throughout.
-/

open Filter Topology Set

noncomputable section
namespace TopometricCounterexample

/-! ### The metric structure -/

inductive Point
  | a (i : ℕ)
  | b (i : ℕ)
  deriving DecidableEq

open Point

instance countable : Countable Point := by
  refine ⟨⟨fun | a i => 2 * i | b i => 2 * i + 1, ?_⟩⟩
  rintro (i|i) (j|j) h <;> simp only [Point.a.injEq, Point.b.injEq] at * <;> omega

instance infinite : Infinite Point :=
  Infinite.of_injective a fun _ _ h => Point.a.inj h

def small : Point → Prop
  | a _ => True
  | b _ => False

open scoped Classical in
def d (x y : Point) : ℝ :=
  if x = y then 0 else if small x ∧ small y then 1 / 2 else 1

instance : MetricSpace Point where
  dist := d
  dist_self x := by simp [d]
  dist_comm x y := by
    by_cases h : x = y
    · subst y; rfl
    simp only [d, if_neg h, if_neg (Ne.symm h)]
    split_ifs <;> first | rfl | tauto
  dist_triangle x y z := by
    by_cases h : x = y
    · subst y; simp [d]
    by_cases k : y = z
    · subst z; simp [d]
    simp only [d, if_neg h, if_neg k]
    split_ifs <;> norm_num
  eq_of_dist_eq_zero := by
    intro x y h
    by_contra hn
    simp only [d, if_neg hn] at h
    split at h <;> norm_num at h

def nonzeroDistances : Set ℝ := {r | ∃ x y : Point, x ≠ y ∧ dist x y = r}

/-- The two positive distances both occur, and there are no others. -/
theorem distance_spectrum : nonzeroDistances = {1 / 2, 1} := by
  ext r
  change (∃ x y : Point, x ≠ y ∧ dist x y = r) ↔ r = 1 / 2 ∨ r = 1
  constructor
  · rintro ⟨x, y, h, rfl⟩
    change d x y = 1 / 2 ∨ d x y = 1
    simp only [d, if_neg h]
    split <;> simp
  · rintro (rfl | rfl)
    · refine ⟨a 0, a 1, by decide, ?_⟩
      change d (a 0) (a 1) = 1 / 2
      norm_num [d, small]
    · refine ⟨a 0, b 0, by decide, ?_⟩
      change d (a 0) (b 0) = 1
      simp [d, small]

theorem bounded (x y : Point) : dist x y ≤ 1 := by
  change d x y ≤ 1
  unfold d
  split_ifs <;> norm_num

theorem close_eq {x y : Point} (h : dist x y < 1 / 2) : x = y := by
  by_contra hn
  change d x y < _ at h
  simp only [d, if_neg hn] at h
  split at h <;> norm_num at h

instance complete : CompleteSpace Point := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (1 / 2) (by norm_num)
  refine ⟨u N, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  exact close_eq (hN N le_rfl n hn)

theorem open_point (x : Point) : IsOpen ({x} : Set Point) := by
  apply Metric.isOpen_iff.mpr
  rintro _ rfl
  exact ⟨1 / 2, by norm_num, fun _ h => close_eq (Metric.mem_ball.mp h)⟩

/-! ### Pointwise topology and uniform metric on the full isometry group -/

abbrev G := Point ≃ᵢ Point
def act (g : G) : Point → Point := fun x => g x
scoped instance pointwise : TopologicalSpace G := TopologicalSpace.induced act inferInstance

theorem eval_cont (x : Point) : Continuous (fun g : G => g x) :=
  (continuous_apply x).comp (show Continuous act from continuous_induced_dom)

def U (g h : G) : ℝ := ⨆ x : Point, dist (g x) (h x)

instance : Nonempty Point := ⟨a 0⟩

theorem eval_le (g h : G) (x : Point) : dist (g x) (h x) ≤ U g h :=
  le_ciSup (f := fun z : Point => dist (g z) (h z))
    ⟨1, by rintro _ ⟨z, rfl⟩; exact bounded _ _⟩ x

def uniformMetric : MetricSpace G where
  dist := U
  dist_self g := by simp [U]
  dist_comm g h := by simp only [U, dist_comm (g _) (h _)]
  dist_triangle g h k := by
    apply ciSup_le
    intro x
    exact (dist_triangle (g x) (h x) (k x)).trans (add_le_add (eval_le g h x) (eval_le h k x))
  eq_of_dist_eq_zero := by
    intro g h e
    apply IsometryEquiv.ext
    intro x
    exact dist_le_zero.mp ((eval_le g h x).trans e.le)

/-- Lower semicontinuity in the pointwise topology, in sublevel form. -/
theorem sublevel_closed (r : ℝ) : IsClosed {z : G × G | U z.1 z.2 ≤ r} := by
  have he : {z : G × G | U z.1 z.2 ≤ r} =
      ⋂ x : Point, {z : G × G | dist (z.1 x) (z.2 x) ≤ r} := by
    ext z
    simp only [mem_setOf_eq, mem_iInter]
    exact ⟨fun h x => (eval_le _ _ x).trans h, fun h => ciSup_le h⟩
  rw [he]
  exact isClosed_iInter fun x => isClosed_le
    (((eval_cont x).comp continuous_fst).dist ((eval_cont x).comp continuous_snd))
    continuous_const

/-- The uniform metric refines the pointwise topology. In fact it is discrete. -/
theorem refines (s : Set G) (_hs : IsOpen s) (g : G) (hg : g ∈ s) :
    ∃ r : ℝ, 0 < r ∧ ∀ h : G, U h g < r → h ∈ s := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  intro h hh
  have e : h = g := IsometryEquiv.ext fun x => close_eq ((eval_le h g x).trans_lt hh)
  exact e.symm ▸ hg

/-! ### The two transpositions -/

def blocks (s t : Equiv.Perm ℕ) : G where
  toEquiv := {
    toFun := fun | a i => a (s i) | b i => b (t i)
    invFun := fun | a i => a (s.symm i) | b i => b (t.symm i)
    left_inv := by rintro (_|_) <;> simp
    right_inv := by rintro (_|_) <;> simp }
  isometry_toFun := by
    apply isometry_iff_dist_eq.mpr
    rintro (i|i) (j|j) <;> change d _ _ = d _ _ <;> simp [d, small]

/-- The B-transposition escapes every fixed coordinate. -/
def flipB (n : ℕ) := Equiv.swap (2 * (n + 1)) (2 * (n + 1) + 1)
def f (n : ℕ) := blocks (Equiv.swap 0 (n + 1)) (flipB n)
def v (n : ℕ) := blocks (Equiv.refl _) (flipB n)
def one : G := IsometryEquiv.refl _
def F : Set G := range f

theorem marker (n : ℕ) : f n (a 0) = a (n + 1) := by
  change a (Equiv.swap 0 (n + 1) 0) = _
  rw [Equiv.swap_apply_left]

theorem conv : Tendsto v atTop (𝓝 one) := by
  apply (Topology.IsInducing.induced act).tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  rintro (i|i)
  · exact tendsto_const_nhds
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with n hn
    change b i = b (flipB n i)
    unfold flipB
    rw [Equiv.swap_apply_of_ne_of_ne (by omega : i ≠ 2 * (n + 1)) (by omega)]

theorem closed_F : IsClosed F := by
  apply isClosed_of_closure_subset
  intro g hg
  let V := (fun k : G => k (a 0)) ⁻¹' {g (a 0)}
  have hV : IsOpen V := (open_point _).preimage (eval_cont _)
  have eg : g ∈ V := rfl
  obtain ⟨_, hn, n, rfl⟩ := mem_closure_iff.mp hg V hV eg
  change f n (a 0) = g (a 0) at hn
  refine ⟨n, IsometryEquiv.ext fun x => ?_⟩
  let W := (fun k : G => k x) ⁻¹' {g x}
  have hW : IsOpen W := (open_point _).preimage (eval_cont _)
  obtain ⟨_, ⟨hm, hx⟩, m, rfl⟩ :=
    mem_closure_iff.mp hg (V ∩ W) (hV.inter hW) ⟨eg, rfl⟩
  change f m (a 0) = g (a 0) at hm
  have he := hm.trans hn.symm
  simp only [marker, Point.a.injEq, Nat.succ.injEq] at he
  subst m
  exact hx

theorem moves_a (n : ℕ) : dist (a 0) (f n (a 0)) = 1 / 2 := by
  rw [marker]
  change d (a 0) (a (n + 1)) = _
  norm_num [d, small]

theorem moves_b (n : ℕ) :
    dist (b (2 * (n + 1))) (f n (b (2 * (n + 1)))) = 1 := by
  change d (b (2 * (n + 1))) (b (flipB n (2 * (n + 1)))) = _
  simp [flipB, Equiv.swap_apply_left, d, small]

theorem near (n : ℕ) : U (v n) (f n) = 1 / 2 := by
  apply le_antisymm
  · apply ciSup_le
    rintro (i|i)
    · change d (a i) (a (Equiv.swap 0 (n + 1) i)) ≤ _
      unfold d
      simp only [small, and_self, if_true]
      split <;> norm_num
    · change dist (b (flipB n i)) (b (flipB n i)) ≤ _
      rw [dist_self]
      norm_num
  · exact (moves_a n).ge.trans (eval_le (v n) (f n) (a 0))

theorem far (n : ℕ) : U one (f n) = 1 := by
  apply le_antisymm (ciSup_le fun _ => bounded _ _)
  exact (moves_b n).ge.trans (eval_le one (f n) (b (2 * (n + 1))))

/-! ### Failure of normality -/

/-- Inclusive metric neighbourhood of a nonempty set. -/
def radiusSet {X : Type*} (δ : X → X → ℝ) (s : Set X) (r : ℝ) :=
  {x : X | (⨅ y : s, δ x y) ≤ r}

/-- Ben Yaacov, Definition 1.2. We use a real infimum only for nonempty sets.
Under the usual extended-distance convention the empty set has empty
finite-radius neighbourhoods, so this omits no condition. Positive
separation means a common strictly positive lower bound on cross-distances. -/
def Normal {X : Type*} [TopologicalSpace X] (δ : X → X → ℝ) : Prop :=
  (∀ s t : Set X, IsClosed s → IsClosed t →
    (∃ r : ℝ, 0 < r ∧ ∀ x ∈ s, ∀ y ∈ t, r ≤ δ x y) →
    ∃ V W : Set X, IsOpen V ∧ IsOpen W ∧ s ⊆ V ∧ t ⊆ W ∧ Disjoint V W) ∧
  (∀ s : Set X, IsClosed s → s.Nonempty → ∀ r : ℝ, 0 < r → IsClosed (radiusSet δ s r))

/-- Every member of F is at uniform distance one from the identity. -/
theorem exact_distance (g : G) (hg : g ∈ F) : U one g = 1 := by
  obtain ⟨n, rfl⟩ := hg
  exact far n

/-- The point-to-set distance appearing in the paper. -/
theorem identity_distance : (⨅ g : F, U one g) = 1 := by
  letI : Nonempty F := ⟨⟨f 0, 0, rfl⟩⟩
  simp only [show (fun g : F => U one g) = (fun _ : F => (1 : ℝ)) from
    funext (fun g => exact_distance g g.property), ciInf_const]

theorem identity_mem_closure : one ∈ closure (radiusSet U F (1 / 2)) := by
  have hv (n : ℕ) : v n ∈ radiusSet U F (1 / 2) := by
    have low : BddBelow (range fun y : F => U (v n) y) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨y, rfl⟩
      exact dist_nonneg.trans (eval_le _ _ (a 0))
    exact (ciInf_le low (⟨f n, n, rfl⟩ : F)).trans (near n).le
  exact mem_closure_of_tendsto conv (Eventually.of_forall hv)

theorem neighborhood_fails : ¬ IsClosed (radiusSet U F (1 / 2)) := by
  intro h
  have he := identity_mem_closure
  rw [h.closure_eq] at he
  change (⨅ g : F, U one g) ≤ 1 / 2 at he
  rw [identity_distance] at he
  norm_num at he

theorem not_normal : ¬ Normal U := fun h =>
  neighborhood_fails (h.2 F closed_F ⟨f 0, 0, rfl⟩ (1 / 2) (by norm_num))

/-! ### The optimal Lipschitz gap -/

theorem closed_one : IsClosed ({one} : Set G) := by
  have he : ({one} : Set G) = ⋂ x : Point, {g : G | g x = one x} := by
    ext g
    simp only [mem_singleton_iff, mem_iInter, mem_setOf_eq]
    exact ⟨by rintro rfl x; rfl, fun h => IsometryEquiv.ext h⟩
  rw [he]
  exact isClosed_iInter fun x => isClosed_eq (eval_cont x) continuous_const

/-- Even the absolute differences of any pointwise-continuous 1-Lipschitz
observable cannot separate {one} and F by any common gap above 1 / 2. -/
theorem lipschitz_gap (φ : G → ℝ) (hc : Continuous φ)
    (hl : ∀ g h : G, |φ g - φ h| ≤ U g h)
    (r : ℝ) (hr : ∀ g ∈ F, r ≤ |φ one - φ g|) : r ≤ 1 / 2 := by
  have closed : IsClosed {g : G | r - 1 / 2 ≤ dist (φ one) (φ g)} :=
    isClosed_le continuous_const (continuous_const.dist hc)
  have he : ∀ᶠ n in atTop, r ≤ |φ one - φ (v n)| + 1 / 2 := by
    refine Eventually.of_forall fun n => (hr (f n) ⟨n, rfl⟩).trans ?_
    have h := (hl (v n) (f n)).trans (near n).le
    have h' := abs_add_le (φ one - φ (v n)) (φ (v n) - φ (f n))
    rw [sub_add_sub_cancel] at h'
    exact h'.trans (add_le_add le_rfl h)
  have hb : ∀ᶠ n in atTop, r - 1 / 2 ≤ dist (φ one) (φ (v n)) := by
    filter_upwards [he] with n hn
    rw [Real.dist_eq]
    exact sub_le_iff_le_add.mpr hn
  have h : r - 1 / 2 ≤ dist (φ one) (φ one) := closed.mem_of_tendsto conv hb
  rw [dist_self] at h
  exact sub_nonpos.mp h

/-- Displacement at a single coordinate gives an admissible function. -/
def displacement (x : Point) (g : G) : ℝ := dist (g x) x

theorem displacement_continuous (x : Point) : Continuous (displacement x) :=
  (eval_cont x).dist continuous_const

theorem displacement_lipschitz (x : Point) (g h : G) :
    |displacement x g - displacement x h| ≤ U g h :=
  (abs_dist_sub_le (g x) (h x) x).trans (eval_le g h x)

theorem displacement_gap (x : Point) (g : G) :
    |displacement x one - displacement x g| = dist x (g x) := by
  change |dist x x - dist (g x) x| = _
  rw [dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg, dist_comm]

/-- For each member of F separately the full unit gap is attained. -/
theorem individual_gap (g : G) (hg : g ∈ F) :
    ∃ φ : G → ℝ, Continuous φ ∧ (∀ s t : G, |φ s - φ t| ≤ U s t) ∧
      |φ one - φ g| = 1 := by
  obtain ⟨n, rfl⟩ := hg
  let x := b (2 * (n + 1))
  exact ⟨displacement x, displacement_continuous x, displacement_lipschitz x,
    (displacement_gap x (f n)).trans (moves_b n)⟩

/-- Displacement at the distinguished point a₀ attains the optimal common gap. -/
def witness : G → ℝ := displacement (a 0)

theorem witness_continuous : Continuous witness :=
  displacement_continuous (a 0)

theorem witness_lipschitz (g h : G) : |witness g - witness h| ≤ U g h :=
  displacement_lipschitz (a 0) g h

theorem witness_value (g : G) (hg : g ∈ F) : |witness one - witness g| = 1 / 2 := by
  obtain ⟨n, rfl⟩ := hg
  exact (displacement_gap (a 0) (f n)).trans (moves_a n)

/-- A gap is a common lower bound on the differences from the identity.
The admissible functions are continuous for the pointwise topology and
1-Lipschitz for the uniform metric. -/
def gaps : Set ℝ :=
  {r | ∃ φ : G → ℝ, Continuous φ ∧ (∀ g h, |φ g - φ h| ≤ U g h) ∧
    ∀ g ∈ F, r ≤ |φ one - φ g|}

theorem sharp_gap : IsGreatest gaps (1 / 2) := by
  refine ⟨⟨witness, witness_continuous, witness_lipschitz,
    fun g hg => (witness_value g hg).ge⟩, ?_⟩
  rintro r ⟨φ, hc, hl, hr⟩
  exact lipschitz_gap φ hc hl r hr

/-- The same closed set witnesses non-normality and a strict loss in the
optimal Lipschitz gap on the full isometry group. -/
theorem counterexample :
    Countable Point ∧ Infinite Point ∧ CompleteSpace Point ∧ nonzeroDistances = {1 / 2, 1} ∧
    IsClosed F ∧ F.Nonempty ∧ IsClosed ({one} : Set G) ∧
    (⨅ g : F, U one g) = 1 ∧ one ∈ closure (radiusSet U F (1 / 2)) ∧
    ¬ IsClosed (radiusSet U F (1 / 2)) ∧ ¬ Normal U ∧ IsGreatest gaps (1 / 2) :=
  ⟨countable, infinite, complete, distance_spectrum, closed_F, ⟨f 0, 0, rfl⟩,
    closed_one, identity_distance, identity_mem_closure,
    neighborhood_fails, not_normal, sharp_gap⟩

#print axioms countable
#print axioms infinite
#print axioms distance_spectrum
#print axioms bounded
#print axioms complete
#print axioms closed_F
#print axioms closed_one
#print axioms exact_distance
#print axioms sublevel_closed
#print axioms refines
#print axioms near
#print axioms individual_gap
#print axioms lipschitz_gap
#print axioms uniformMetric
#print axioms not_normal
#print axioms sharp_gap
#print axioms counterexample
end TopometricCounterexample

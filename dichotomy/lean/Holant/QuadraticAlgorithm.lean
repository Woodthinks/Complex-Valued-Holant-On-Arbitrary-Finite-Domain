import Holant.QuadraticGenerators

/-!
# A generator algorithm for finite quadratic sums

The evaluator receives an annihilating integer, the group order and a spanning
list. It never requests an enumeration of the group or any of its subgroups.
Each nonlinear step searches a list of pairs, extends at most e representatives
and makes at most one recursive call. A linear phase is tested on the generators.
-/

set_option autoImplicit false

namespace Holant.Quadratic

variable {G K : Type} [AddCommGroup G] [Field K] [DecidableEq K]

namespace Phase

variable (Q : Phase G K) (L : List G)

def pairs : List (G × G) := L.flatMap fun x => L.map (x, ·)

omit [AddCommGroup G] in
theorem pairs_length : (pairs L).length = L.length ^ 2 := by
  simp only [pairs,List.length_flatMap,List.length_map,List.map_const',List.sum_replicate_nat,pow_two]

def pivot : Option (G × G) :=
  (pairs L).find? fun a => decide (Q.pair a.1 a.2 ≠ 1)

theorem pivot_valid {p : G × G} (h : Q.pivot L = some p) :
    Q.pair p.1 p.2 ≠ 1 := by
  unfold pivot at h
  simpa only [decide_eq_true_eq] using List.find?_some h

theorem pivot_none (hL : Spans L) (h : Q.pivot L = none) :
    ∀ x y, Q.pair x y = 1 := by
  have hgen : ∀ x ∈ L, ∀ y ∈ L, Q.pair x y = 1 := by
    intro x hx y hy
    have hmem : (x,y) ∈ pairs L :=
      List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩
    unfold pivot at h
    simpa only [decide_eq_true_eq,not_not] using List.find?_eq_none.mp h (x,y) hmem
  apply hL
  · exact Q.zero_pair
  · intro x hx
    apply hL
    · exact Q.pair_zero x
    · exact hgen x hx
    · intro y z hy hz
      rw [Q.biadd,hy,hz,one_mul]
  · intro x y hx hy z
    rw [Q.add_pair,hx,hy,one_mul]

/-- Test all generator values in the linear branch. -/
def linear (size : ℕ) : K :=
  if L.all (fun x => decide (Q.val x = 1)) then (size : K) else 0

theorem linear_correct [Fintype G] (hL : Spans L) (h : Q.pivot L = none) :
    Q.linear L (Fintype.card G) = Q.gauss := by
  have hp := Q.pivot_none L hL h
  unfold linear
  split
  next hall =>
    symm
    apply Q.trivial_gauss
    apply hL
    · exact Q.zero
    · exact fun x hx => of_decide_eq_true (List.all_eq_true.mp hall x hx)
    · intro x y hx hy
      rw [Q.shift,hx,hy,hp,one_mul,one_mul]
  next hn =>
    have hex : ∃ x ∈ L, Q.val x ≠ 1 := by
      by_contra! hx
      exact hn (List.all_eq_true.mpr fun x hx' => decide_eq_true (hx x hx'))
    obtain ⟨x,_,hx⟩ := hex
    exact (Q.linear_zero hp hx).symm

/-- The least positive root exponent in the scan, or zero if absent. -/
def firstRoot (z : K) : ℕ → ℕ
  | 0 => 0
  | k+1 => let m := firstRoot z k
           if m ≠ 0 then m else if z^(k+1) = 1 then k+1 else 0

theorem firstRoot_eq {x : G} (hpos : 0 < Q.width x) (k : ℕ) :
    firstRoot (Q.pair x x) k = if Q.width x ≤ k then Q.width x else 0 := by
  induction k with
  | zero => simp only [firstRoot, Nat.not_le_of_gt hpos,↓reduceIte]
  | succ k ih =>
    rw [firstRoot,ih]
    by_cases hk : Q.width x ≤ k
    · simp only [hk,hk.trans (Nat.le_succ k),ne_eq,hpos.ne',↓reduceIte,not_false_eq_true]
    · by_cases hsucc : Q.width x ≤ k+1
      · have he : k+1 = Q.width x := Nat.le_antisymm (Nat.lt_of_not_ge hk) hsucc
        have hpow : Q.pair x x ^ (k+1) = 1 := he.symm ▸ (Q.width_root x).pow_eq_one
        simp only [hk,hsucc,ne_eq,not_true_eq_false,↓reduceIte,hpow]
        exact he
      · have hpow : Q.pair x x ^ (k+1) ≠ 1 := fun h =>
          hsucc (Nat.le_of_dvd (Nat.succ_pos _) (orderOf_dvd_of_pow_eq_one h))
        simp only [hk,hsucc,ne_eq,not_true_eq_false,↓reduceIte,hpow]

variable {e : ℕ} (he : 0 < e) (hb : ∀ z : G, e • z = 0)

include he hb in
theorem firstRoot_width (x : G) : firstRoot (Q.pair x x) e = Q.width x := by
  have hd := Q.width_dvd hb x
  rw [Q.firstRoot_eq (Nat.pos_of_dvd_of_pos hd he)]
  simp only [Nat.le_of_dvd he hd,↓reduceIte]

include he hb in
theorem cover (hL : Spans L) (x : G) :
    ∀ z, ∃ a ∈ (Q.cut x).reps L e, Q.pair x a = Q.pair x z :=
  (Q.cut x).cover L (Q.cut_bound x he hb) hL

def surviving (x : G) (e m : ℕ) : Option G :=
  ((Q.cut x).reps L e).find? fun a => decide (Q.multiplier x m a = 1)

theorem surviving_valid {x a : G} {m : ℕ} (h : Q.surviving L x e m = some a) :
    Q.multiplier x m a = 1 := by
  unfold surviving at h
  simpa only [decide_eq_true_eq] using List.find?_some h

include he hb in
theorem surviving_none (hL : Spans L) {x : G} {m : ℕ}
    (h : Q.surviving L x e m = none) : ∀ z, Q.multiplier x m z ≠ 1 := by
  intro z hz
  obtain ⟨a,ha,heq⟩ := Q.cover L he hb hL x z
  unfold surviving at h
  apply List.find?_eq_none.mp h a ha
  apply decide_eq_true
  unfold multiplier at hz ⊢
  rwa [heq]

end Phase

/-- Data carried by the recursion. In particular the order is a number supplied
with the input, and computing it by exhausting all elements is unnecessary. -/
structure Input (K : Type) [Field K] (e : ℕ) where
  G : Type
  [group : AddCommGroup G]
  Q : Phase G K
  L : List G
  order : ℕ
  spans : Spans L
  exponent : ∀ z : G, e • z = 0

attribute [instance] Input.group

namespace Input

variable {e : ℕ} (S : Input K e) (he : 0 < e)

def child (x a : S.G) : Input K e where
  G := S.Q.kernel x
  Q := S.Q.restrict (S.Q.kernel x) a
  L := (S.Q.cut x).generators S.L (S.Q.cover S.L he S.exponent S.spans x)
  order := S.order / ((S.Q.cut x).reps S.L e).length
  spans := (S.Q.cut x).generators_span S.L (S.Q.cover S.L he S.exponent S.spans x) S.spans
  exponent z := Subtype.ext (S.exponent z)

theorem child_length (x a : S.G) :
    (S.child he x a).L.length ≤ S.L.length + (e+1)^2 := by
  change ((S.Q.cut x).generators _ _).length ≤ _
  rw [Coloring.generators_length]
  exact Nat.add_le_add_left (Nat.pow_le_pow_left
    (Nat.succ_le_succ ((S.Q.cut x).reps_length S.L (S.Q.cut_bound x he S.exponent) e)) 2) _

theorem child_order [Fintype S.G] (h : S.order = Fintype.card S.G) (x a : S.G)
    [Fintype (S.Q.kernel x)] :
    (S.child he x a).order = Fintype.card (S.Q.kernel x) := by
  change S.order / _ = _
  rw [h]
  exact (S.Q.cut x).kernel_card S.L (S.Q.cut_bound x he S.exponent) S.spans

/-- The fuel is one plus the binary logarithm of the order at the top call. -/
def run (he : 0 < e) : ℕ → Input K e → K
  | 0, _ => 0
  | k+1, S =>
    match S.Q.pivot S.L with
    | none => S.Q.linear S.L S.order
    | some p =>
      let x := p.1
      let m := Phase.firstRoot (S.Q.pair x x) e
      match S.Q.surviving S.L x e m with
      | none => 0
      | some a => S.Q.outer x a m * run he k (S.child he x a)

theorem run_correct (fuel : ℕ) [Fintype S.G] (h : S.order = Fintype.card S.G)
    (hf : S.order < 2 ^ fuel) : run he fuel S = S.Q.gauss := by
  classical
  induction fuel generalizing S with
  | zero =>
    rw [pow_zero,h] at hf
    exact False.elim (Nat.not_lt_of_ge Fintype.card_pos hf)
  | succ k ih =>
    rw [run]
    cases hp : S.Q.pivot S.L with
    | none =>
      rw [h]
      exact S.Q.linear_correct S.L S.spans hp
    | some p =>
      let x := p.1
      let H := S.Q.kernel x
      let hfin : Fintype (S.Q.kernel x) := Fintype.ofFinite _
      have hw := S.Q.firstRoot_width he S.exponent x
      have hne : S.Q.pair x p.2 ≠ 1 := S.Q.pivot_valid S.L hp
      have half : 2 * Fintype.card H ≤ Fintype.card S.G := S.Q.kernel_half hne
      have ht : Fintype.card H < 2 ^ k := by
        rw [h,pow_succ'] at hf
        exact Nat.lt_of_mul_lt_mul_left (half.trans_lt hf)
      dsimp only
      rw [hw]
      cases ha : S.Q.surviving S.L x e (S.Q.width x) with
      | none =>
        exact (S.Q.empty_fibers (S.Q.width_root x)
          (S.Q.surviving_none S.L he S.exponent S.spans ha)).symm
      | some a =>
        have ho := S.child_order he h x a
        have hr := @ih (S.child he x a) hfin ho (ho.trans_lt ht)
        rw [S.Q.factor (S.Q.width_pos x) (S.Q.width_root x) (S.Q.surviving_valid S.L ha)]
        exact congrArg (S.Q.outer x a (S.Q.width x) * ·) hr

def evaluate : K := run he (S.order.log2 + 1) S

theorem evaluate_correct [Fintype S.G] (h : S.order = Fintype.card S.G) :
    S.evaluate he = ∑ z, S.Q.val z :=
  S.run_correct he _ h Nat.lt_log2_self

end Input

end Holant.Quadratic

import Holant.QuadraticLocal
import Mathlib.Tactic.GCongr

/-!
# Bounds on the searches in quadratic evaluation

The cost below counts entries of search lists. Each branch reserves its full
list even when a search terminates early. The count includes calls to the
color map during duplicate removal, the generator corrections and three
separate computations of representatives (search, order and generators).
Arithmetic inside one oracle call is accounted for separately by the caller.
-/

set_option autoImplicit false

namespace Holant.Quadratic

open Holant.ClassicalSum

variable {G C K : Type} [AddCommGroup G] [DecidableEq C] [Field K] [DecidableEq K]
  {b e m : ℕ}

namespace Coloring

variable (Q : Coloring G C) (L : List G)

/-- Number of color evaluations by duplicate removal. -/
def retainCalls : List G → ℕ
  | [] => 0
  | _ :: R => retainCalls R + (1 + (retain Q.color R).length)

theorem retained (hb : Q.Bounded b) (R : List G) :
    (retain Q.color R).length ≤ b := by
  let Y := (retain Q.color R).map Q.color
  have he : Y.toFinset.card = (retain Q.color R).length :=
    (List.toFinset_card_of_nodup (retain_nodup Q.color R)).trans (List.length_map _)
  rw [← he]
  apply hb
  intro c hc
  obtain ⟨y,_,hy⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
  exact ⟨y,hy⟩

theorem retainCalls_le (hb : Q.Bounded b) (R : List G) :
    Q.retainCalls R ≤ R.length * (1+b) := by
  induction R with
  | nil => simp [retainCalls]
  | cons y R ih =>
    rw [retainCalls,List.length_cons,Nat.succ_mul]
    exact Nat.add_le_add ih (Nat.add_le_add_left (Q.retained hb R) _)

/-- Charge one entry per candidate constructed and every call to the color map. -/
def rounds : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    let X := extensions L (Q.reps L k)
    rounds k + (X.length + Q.retainCalls X)

theorem rounds_le (hb : Q.Bounded b) (k : ℕ) (hm : L.length ≤ m) :
    Q.rounds L k ≤ k * (b * (1+m) * (1+(1+b))) := by
  induction k with
  | zero => simp [rounds]
  | succ k ih =>
    rw [rounds,Nat.succ_mul]
    apply Nat.add_le_add ih
    let X := extensions L (Q.reps L k)
    have hx : X.length ≤ b * (1+m) := by
      rw [extensions_length]
      exact Nat.mul_le_mul (Q.reps_length L hb k) (Nat.add_le_add_left hm _)
    rw [Nat.mul_add (b * (1+m)),Nat.mul_one]
    exact Nat.add_le_add hx ((Q.retainCalls_le hb X).trans (Nat.mul_le_mul_right _ hx))

/-- At most b lookups for a representative, with two colors per comparison.
Each correction also uses one zero-color test and one subtraction. -/
def cost (b : ℕ) : ℕ :=
  3 * Q.rounds L b + (Q.reps L b).length +
    (candidates L (Q.reps L b)).length * (2 + 2 * (Q.reps L b).length)

def budget (b m : ℕ) : ℕ :=
  3 * (b * (b * (1+m) * (1+(1+b)))) + b +
    (m + (b+1)^2) * (2 + 2*b)

theorem cost_le (hb : Q.Bounded b) (hm : L.length ≤ m) :
    Q.cost L b ≤ budget b m := by
  have hr := Q.reps_length L hb b
  have hs := Q.rounds_le L hb b hm
  simp only [cost,candidates,List.length_append,List.length_flatMap,List.length_map,List.map_const',
    List.sum_replicate_nat,List.length_cons,budget,pow_two]
  gcongr

end Coloring

namespace Cell

variable (S : Cell G)

def cost : List (Equation G b) → Cell G → ℕ
  | [], _ => 0
  | E :: Es, S =>
    (S.pullback E).cost S.L b + match S.find E with
    | none => 0
    | some x => cost Es (S.cut E x)

theorem cost_le (Es : List (Equation G b)) (hm : S.L.length + Es.length * (b+1)^2 ≤ m) :
    cost Es S ≤ Es.length * Coloring.budget b m := by
  induction Es generalizing S with
  | nil => simp [cost]
  | cons E Es ih =>
    rw [cost,List.length_cons,Nat.succ_mul,add_comm (_ * _)]
    apply Nat.add_le_add ((S.pullback E).cost_le S.L (S.pullback_bound E)
      ((Nat.le_add_right _ _).trans hm))
    cases hs : S.find E with
    | none => exact Nat.zero_le _
    | some x =>
      apply ih
      have hx := S.cut_length E x
      rw [List.length_cons,Nat.succ_mul] at hm
      omega

end Cell

namespace Input

variable (S : Input K e) (he : 0 < e)

/-- Full list of generator pairs, test of the linear part, root scan, kernel
work and terms of the outer sum. Only one recursive branch is followed. -/
def cost (he : 0 < e) : ℕ → Input K e → ℕ
  | 0, _ => 0
  | k+1, S =>
    (Phase.pairs S.L).length + match S.Q.pivot S.L with
    | none => S.L.length
    | some p =>
      let x := p.1
      let w := Phase.firstRoot (S.Q.pair x x) e
      e + (S.Q.cut x).cost S.L e + match S.Q.surviving S.L x e w with
      | none => 0
      | some a => w + cost he k (S.child he x a)

def budget (e m : ℕ) := m^2 + (m + (e + Coloring.budget e m + e))

theorem cost_le (k : ℕ) (hm : S.L.length + k * (e+1)^2 ≤ m) :
    cost he k S ≤ k * budget e m := by
  induction k generalizing S with
  | zero => simp [cost]
  | succ k ih =>
    have hL : S.L.length ≤ m := (Nat.le_add_right _ _).trans hm
    rw [cost,Phase.pairs_length,Nat.succ_mul,budget]
    have hpair := Nat.pow_le_pow_left hL 2
    cases hp : S.Q.pivot S.L with
    | none =>
      dsimp only
      omega
    | some p =>
      dsimp only
      let x := p.1
      let w := Phase.firstRoot (S.Q.pair x x) e
      have hw : w ≤ e := by
        unfold w
        rw [S.Q.firstRoot_width he S.exponent]
        exact Nat.le_of_dvd he (S.Q.width_dvd S.exponent _)
      have hc := (S.Q.cut x).cost_le S.L (S.Q.cut_bound x he S.exponent) hL
      cases ha : S.Q.surviving S.L x e w with
      | none =>
        change S.L.length^2 + (e + (S.Q.cut x).cost S.L e + 0) ≤ _
        omega
      | some a =>
        have hh := S.child_length he x a
        rw [Nat.succ_mul] at hm
        have hk := ih (S.child he x a) (by omega)
        unfold budget at hk
        change S.L.length^2 + (e + (S.Q.cut x).cost S.L e + (w + cost he k (S.child he x a))) ≤ _
        omega

end Input

namespace Weight

variable (L : List (Weight G K b)) (he : 0 < e) (hb : ∀ z : G, e • z = 0)
  (gens : List G) (span : Spans gens) {n : ℕ} (hn : n = Nat.card G)

def cost [Finite G] : ℕ :=
  Cell.cost (L.map Weight.eqn) (Cell.start gens span n) +
    match h : solveSupport L gens span (n := n) with
    | none => 0
    | some S => Input.cost he (S.order.log2+1) (input L hb S (support_some L gens span hn h).2)

theorem cost_le [Finite G] {t : ℕ} (ht : n.log2+1 ≤ t)
    (hm : gens.length + L.length * (b+1)^2 + t * (e+1)^2 ≤ m) :
    cost L he hb gens span hn ≤ L.length * Coloring.budget b m + t * Input.budget e m := by
  have hs : (Cell.start gens span n).L.length + (L.map Weight.eqn).length * (b+1)^2 ≤ m := by
    rw [List.length_map]
    exact (Nat.le_add_right _ _).trans hm
  have cc := (Cell.start gens span n).cost_le (L.map Weight.eqn) hs
  rw [List.length_map] at cc
  rw [cost]
  apply Nat.add_le_add cc
  split
  next => exact Nat.zero_le _
  next S h =>
    have hs' := support_correct L gens span hn
    rw [h] at hs'
    have ho : S.order ≤ n := by
      rw [hn,show S.order = Nat.card S.A from hs'.1]
      exact Nat.card_le_card_of_injective _ S.inj
    have ht' : S.order.log2+1 ≤ t := by
      apply Nat.le_trans _ ht
      apply Nat.succ_le_succ
      have hn' : 0 < n := by rw [hn]; exact Nat.card_pos
      by_cases hS : S.order = 0
      · simp [hS]
      exact (Nat.le_log2 hn'.ne').mpr (((Nat.le_log2 hS).mp le_rfl).trans ho)
    have hwidth : S.L.length + (S.order.log2+1)*(e+1)^2 ≤ m :=
      (Nat.add_le_add hs'.2.1 (Nat.mul_le_mul_right _ ht')).trans hm
    exact (Input.cost_le _ he _ hwidth).trans (Nat.mul_le_mul_right _ ht')

end Weight

namespace Product

variable {n d : ℕ} {D : Fin n → Type} [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)]
  (letters : ∀ i, List (D i)) (full : ∀ i x, x ∈ letters i)
  (hd : ∀ i, Fintype.card (D i) ≤ d)
  (L : List (Weight (∀ i, D i) K b))

include hd in
theorem depth : (∏ i, Fintype.card (D i)).log2 + 1 ≤ d*n+1 := by
  apply Nat.succ_le_succ
  have hp : 0 < ∏ i, Fintype.card (D i) := by
    rw [order]
    exact Nat.card_pos
  have hpow : (∏ i, Fintype.card (D i)) ≤ 2^(d*n) := by
    rw [Nat.pow_mul]
    exact (order_bound hd).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le n)
  have h := (Nat.le_log2 (pow_ne_zero (d*n) (by decide : 2 ≠ 0))).mpr
    (((Nat.le_log2 hp.ne').mp le_rfl).trans hpow)
  simpa only [Nat.log2_two_pow] using h

/-- For fixed d and b this is a polynomial in the number of variables and
the number of local tables. -/
theorem cost_le (hl : ∀ i, (letters i).length ≤ d) :
    let t := d*n+1
    let m := n*d + L.length*(b+1)^2 + t*(d.factorial+1)^2
    Weight.cost L (Nat.factorial_pos d) (annihilate hd) (generators letters)
      (spans letters full) order ≤
      L.length * Coloring.budget b m + t * Input.budget d.factorial m := by
  apply Weight.cost_le _ _ _ _ _ _ (depth hd)
  exact Nat.add_le_add_right (Nat.add_le_add_right (length letters hl) _) _

end Product

end Holant.Quadratic


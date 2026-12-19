import Holant.CookSheets

/-!
# Exact coefficient of the cover

For anchor zero, real sheets alone contribute and their score is exactly
the graph score. Anchor one contributes at least n just from its fixed
slots. Since the requested cardinality is below n, no pinned spin or
division of a multiplicity is required.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Sheets
open scoped Classical

private theorem count_split (u v a b : ℕ) :
    (∑ k : Fin (u+v), if k.val < u then a else b) = u*a + v*b := by
  rw [← finSumFinEquiv.sum_comp,Fintype.sum_sum_type]
  simp

variable (t : Task)

def low (c : Spins t) (b : Bool) (i : Fin t.n) : ℕ := if spin t c b i then 1 else 0

def high (c : Spins t) (b : Bool) (i j : Fin t.n) : ℕ :=
  if spin t c b i && spin t c (turn t i j b) j then 1 else 0

def bonus (c : Spins t) := ∑ b, ∑ i, ∑ j, high t c b i j

def score (c : Spins t) := weight c.2 + (if c.1 then t.n else 0) + t.n * bonus t c

def energy (c : Spins t) (s : Sheet t) : ℕ :=
  if color t c s && color t c (cross t s) then 1 else 0

theorem by_slot (c : Spins t) (b : Bool) (i j : Fin t.n) :
    (∑ k, energy t c (b,i,j,k)) =
      base t * low t c b i + (t.n * gap t) * high t c b i j := by
  rw [← count_split]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : k.val < base t
  · simp [energy,color,cross,h,low]
  · simp [energy,color,cross,h,high]

theorem low_total (c : Spins t) : (∑ b, ∑ i, low t c b i) =
    weight c.2 + (if c.1 then t.n else 0) := by
  rw [Fintype.sum_bool]
  cases h : c.1 <;> simp [low,spin,weight,h,Nat.add_comm]

theorem total (c : Spins t) : (∑ s, energy t c s) = gap t * score t c := by
  simp only [Sheet,Half,Row,Fintype.sum_prod_type,by_slot,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,← Finset.mul_sum]
  rw [low_total]
  unfold score bonus gap
  ring

theorem bonus_false (σ : Fin t.n → Bool) : bonus t (false,σ) = t.violations σ := by
  have h (i j : Fin t.n) : high t (false,σ) false i j = t.hit σ i j := by
    by_cases e : t.bad i j <;> simp [high,turn,spin,Task.hit,e]
  have g (i j : Fin t.n) : high t (false,σ) true i j = 0 := by simp [high,spin]
  simp [bonus,g,h,Task.violations]

theorem score_iff (c : Spins t) : score t c = t.m ↔
    c.1 = false ∧ independent t.bad t.m c.2 := by
  rcases c with ⟨_|_,σ⟩
  · simp [score,bonus_false,← t.score_iff,Task.score]
  · have h := t.small
    refine iff_of_false ?_ (fun e => Bool.noConfusion e.1)
    change weight σ + t.n + t.n * bonus t (true,σ) ≠ t.m
    omega

theorem cover_value : (instanceCover t).value Bouquet.T = (packed (gap t) (score t) : ℂ) := by
  rw [partition,packed,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro c _
  have w (s : Sheet t) : Bouquet.table (color t c s) (color t c (cross t s)) =
      (2 : ℂ) ^ energy t c s := by
    unfold Bouquet.table energy
    split <;> simp
  simp only [w,Finset.prod_pow_eq_pow_sum,total,Nat.cast_pow,Nat.cast_ofNat,pow_mul]

theorem capacity : Fintype.card (Spins t) < 2^(gap t) := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,← pow_succ']
  apply Nat.pow_lt_pow_right (by decide)
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
    (Nat.le_mul_of_pos_left _ (t.positive.trans t.small))

private theorem anchor {X : Type} [Fintype X] (p : X → Prop) :
    models (fun c : Bool × X => c.1 = false ∧ p c.2) = models p := by
  refine models_equiv ⟨fun c => ⟨c.val.2,c.property.2⟩,fun x => ⟨(false,x.val),rfl,x.property⟩,
    ?_,fun _ => rfl⟩
  intro c
  exact Subtype.ext (Prod.ext c.property.1.symm rfl)

theorem extract : packed (gap t) (score t) / 2^(gap t*t.m) % 2^(gap t) = t.eval := by
  rw [packed_digit _ _ _ (capacity t) (score_iff t),anchor]
  exact congrArg (fun F => @models (Fin t.n → Bool) F (independent t.bad t.m))
    (Subsingleton.elim _ _)

end Holant.Cook.Sheets

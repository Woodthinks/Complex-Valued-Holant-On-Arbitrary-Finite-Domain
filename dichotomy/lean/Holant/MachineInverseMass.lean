import Holant.MachineCorrelation

/-!
# A nonzero inverse mass and a simultaneous lift

Translate the ratio in every possible direction of the coordinate
being summed. Its correlation with the unshifted row is either zero
or exactly the cardinality of the live set. The latter occurs for the
identity. Thus the inverse mass is nonzero in sufficiently large
characteristic. One further correlation supplies a lift for *all*
rows at once.
-/

set_option autoImplicit false
namespace Holant.Oracle.Polar

variable {G T K : Type} [AddCommGroup G] [AddCommGroup T] [Fintype T] [Field K]
variable {p : ℕ} [CharP K p]
variable (u : T →+ G) {f : G → K} {x d : G}

omit [CharP K p] in
theorem Regular.corr_nonzero (h : Regular f) (hx : f x ≠ 0)
    (hn : corr u f x d ≠ 0) : f (x+d) ≠ 0 := by
  obtain ⟨a,_,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have hj : f (x+u a) ≠ 0 := fun h0 => ha (by simp [ratio,h0])
  exact h.move hj (fun h0 => ha (by simp [ratio,h0])) hx

omit [CharP K p] in
theorem Regular.corr_count [DecidableEq K] (h : Regular f)
    (hx : f x ≠ 0) (hs : aggregate u f x ≠ 0)
    (t : T) (hn : corr u f x (u t) ≠ 0) :
    corr u f x (u t) = ↑(Finset.univ.filter (fun a => f (x+u a) ≠ 0)).card := by
  have hd := h.corr_nonzero u hx hn
  have hc := h.uniform_of_corr u hx hn
  have he : ratio f (u t) x = 1 := by
    apply mul_right_cancel₀ hs
    rw [one_mul,← h.sum_rule u hx hd hc hx,translated]
  rw [corr,← nsmul_one,← Finset.sum_const,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h' : f (x+u a) = 0
  · simp [ratio,h']
  · simp only [hc a h',he,h',ne_eq,not_false_eq_true,↓reduceIte]

omit [AddCommGroup T] in
theorem counts_nonzero (hp : Fintype.card T < p) (s : Finset T) (hs : s.Nonempty) :
    (s.card : K) ≠ 0 := by
  rw [Ne,CharP.cast_eq_zero_iff K p]
  exact fun hz => (Nat.not_lt.mpr (Nat.le_of_dvd (Finset.card_pos.mpr hs) hz))
    ((Finset.card_le_univ _).trans_lt hp)

theorem Regular.inverse_nonzero (h : Regular f) (hp : Fintype.card T < p)
    (hx : f x ≠ 0) (hs : aggregate u f x ≠ 0) : inverseMass u f x ≠ 0 := by
  classical
  let a := Finset.univ.filter (fun t => f (x+u t) ≠ 0)
  have ha : (a.card : K) ≠ 0 := counts_nonzero hp a ⟨0,by simp [a,hx]⟩
  have at_zero : corr u f x (u 0) = a.card := by
    unfold a corr
    rw [← nsmul_one,← Finset.sum_const,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : f (x+u t) = 0 <;> simp [ratio,ht]
  let b := Finset.univ.filter (fun t => corr u f x (u t) ≠ 0)
  have hb : (b.card : K) ≠ 0 := counts_nonzero hp b ⟨0,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,ne_of_eq_of_ne at_zero ha⟩⟩
  have eq : aggregate u f x * inverseMass u f x = (b.card : K) * (a.card : K) := by
    have q := correlation u f x 0
    simp only [zero_add,add_zero] at q
    rw [← q,← nsmul_eq_mul,← Finset.sum_const]
    unfold b
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t _
    split
    · next ht => exact h.corr_count u hx hs _ ht
    · next ht => exact not_not.mp ht
  exact (mul_ne_zero_iff.mp (ne_of_eq_of_ne eq (mul_ne_zero hb ha))).2

/-- A single lift simultaneously gives all nonzero normalized ratios. -/
theorem Regular.lift (h : Regular f) (hp : Fintype.card T < p)
    (hx : f x ≠ 0) (hs : aggregate u f x ≠ 0) (ht : aggregate u f (x+d) ≠ 0) :
    ∃ a : G, f (x+a) ≠ 0 ∧
      ∀ y, f y ≠ 0 → aggregate u f (y+d) = ratio f a y * aggregate u f y := by
  have z : (∑ t, corr u f x (d+u t)) ≠ 0 := by
    rw [correlation]
    exact mul_ne_zero ht (h.inverse_nonzero u hp hx hs)
  obtain ⟨t,_,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero z
  have k := h.corr_nonzero u hx he
  refine ⟨d+u t,k,fun y hy => ?_⟩
  rw [← h.sum_rule u hx k (h.uniform_of_corr u hx he) hy,← add_assoc,translated]

end Holant.Oracle.Polar

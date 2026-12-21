import Framework.FourRows

/-! All five examples at a fixed row share the whole projective binary table. The convention includes zero and keeps nonzero singular directions. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Holant.Framework.Examples
open BinaryCode Structure Matrix

variable {c : Kind} {v e : ℕ} {r : Row} {M : Mat}

def flatten (i : Tag) := if i=some 3 then some 2 else i

theorem flat_degree (d : Kind) {i : Tag} (h : ¬special c i) : ar d (flatten i)=ar c i := by
  rcases i with _|i
  · rfl
  fin_cases i
  · rfl
  · rfl
  · rfl
  cases c
  · rfl
  · exact (h ⟨rfl,rfl⟩).elim
  · exact (h ⟨rfl,rfl⟩).elim
  · exact (h ⟨rfl,rfl⟩).elim
  · rfl

theorem flat_x (r : Row) (d : Kind) {i : Tag} (h : ¬special c i) (x) :
    X r d (flatten i) (x ∘ finCongr (flat_degree d h))=X r c i x := by
  rcases i with _|i
  · rfl
  fin_cases i
  · rfl
  · rfl
  · rfl
  cases c
  · rfl
  · exact (h ⟨rfl,rfl⟩).elim
  · exact (h ⟨rfl,rfl⟩).elim
  · exact (h ⟨rfl,rfl⟩).elim
  · rfl

variable (d : Kind) {G : Graph c v e Bool} (k : marked G=∅)

def flat_graph (k : marked G=∅) : Graph d v e Bool where
  label := flatten ∘ G.label
  pin := (Equiv.sigmaCongrRight (fun w => finCongr (flat_degree d (no_mark k w)))).trans G.pin

include k
theorem flat_clean : marked (flat_graph d k)=∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro a t
  have q : flatten (G.label a)=some 3 := (Finset.mem_filter.mp t).2.2
  unfold flatten at q
  split at q
  · contradiction
  · contradiction

theorem flat_eval (r : Row) :
    (flat_graph d k).eval (X r d)=G.eval (X r c) := by
  funext x
  apply Finset.sum_congr rfl
  intro u _
  refine Finset.prod_congr rfl fun a _ => ?_
  exact flat_x r d (no_mark k a) (G.port u x a)
omit k

theorem replacement (h : M ∈ ordinary (lang r c)) (n : M ≠ 0) :
    ∃ N ∈ ordinary (lang r d), N ≠ 0 ∧ scalarOrbit N=scalarOrbit M := by
  obtain ⟨T,rfl⟩ := h
  obtain ⟨q,β,b,f⟩ := entries T n
  let H := flat_graph d q
  obtain ⟨γ,z,y⟩ := scalar_y (flat_clean d q)
  have e : (γ/β) • bend T=bend (actual r H) := by
    ext i j
    rw [Matrix.smul_apply,smul_eq_mul,f]
    have t : (fun u : Bool => if u then j else i) =
        both (ends i.1 j.1) (ends i.2 j.2) := by funext l;cases l <;> rfl
    rw [bend,of_apply,values_eq,t]
    change _=eval r H (both _ _)
    rw [factor_xy,y,flat_eval]
    change _=_*(if i.2=j.2 then γ else 0)
    by_cases a : i.2=j.2
    · rw [ite_eq_left a,ite_eq_left a];field_simp
    · simp only [ite_eq_right a,mul_zero]
  refine ⟨_,⟨actual r H,rfl⟩,?_,(scalarOrbit_eq_iff.mpr ⟨_,div_ne_zero z b,e⟩).symm⟩
  rw [← e]
  exact smul_ne_zero (div_ne_zero z b) n

def binaryTable (F : Alphabet D) : Set (Set Mat) := insert (scalarOrbit 0)
  (scalarOrbit '' {A | A ∈ ordinary F ∧ A ≠ 0})

theorem inclusion (r : Row) (c : Kind) :
    binaryTable (lang r c) ⊆ binaryTable (lang r d) := by
  rintro a (t|⟨M,⟨h,n⟩,rfl⟩)
  · exact Or.inl t
  obtain ⟨N,m,u,z⟩ := replacement d h n
  exact Or.inr ⟨N,⟨m,u⟩,z⟩

theorem same_table (r : Row) (c d : Kind) :
    binaryTable (lang r c)=binaryTable (lang r d) :=
  Set.Subset.antisymm (inclusion _ _ _) (inclusion _ _ _)

end Holant.Framework.Examples

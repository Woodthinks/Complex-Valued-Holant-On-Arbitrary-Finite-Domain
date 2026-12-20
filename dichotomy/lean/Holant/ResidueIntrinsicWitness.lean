import Holant.ResidueIntrinsicMarginal

/-! Every local direction at a minimal dependence has a witness which
is a tensor product of Pauli operators at the other positions. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change.Observation
open Matrix Channel Bundle
open scoped Classical MatrixOrder ComplexOrder Kronecker

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] {s : Finset I} {j : I}
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)] [∀ i,DecidableEq (D i)]
  (f : Config D → ℂ) (P : ∀ i, Op (D i))

variable {G : s → Type} [∀ t,Fintype (G t)] [∀ t,AddCommGroup (G t)]
  (T : ∀ t : s,Projective (D t) (G t)) (N : Op (D j))

def placed (b : Config G) (i : I) : Op (D i) :=
  if h : i ∈ s then (T ⟨i,h⟩).U (b ⟨i,h⟩) else 1

def tagged (b : Config G) (i : I) : Op (D i) :=
  Function.update (placed T b) j N i

omit [Fintype I] [∀ (i : I), Nonempty (D i)] in
theorem tagged_at (b : Config G) : tagged T N b j = N :=
  Function.update_self _ _ _

omit [Fintype I] [∀ (i : I), Nonempty (D i)] in
theorem tagged_rest (out : j ∉ s) (b : Config G) (i : s) :
    tagged T N b i = (T i).U (b i) := by
  have ne : i.val ≠ j := fun e => out (e ▸ i.property)
  rw [tagged,Function.update_of_ne ne,placed,dite_eq_left i.property]

omit [Fintype I] [∀ (i : I), Nonempty (D i)] in
theorem restrict_tagged (b : Config G) :
    select (tagged T N b) (insert j s) = tagged T N b := by
  funext i
  by_cases e : i = j
  · simp [select,e]
  by_cases a : i ∈ s
  · simp [select,a]
  simp [select,tagged,placed,e,a]

theorem tagged_action (out : j ∉ s) (b : Config G) :
    star f ⬝ᵥ (kron (tagged T N b) *ᵥ f) =
      test (reduced f ((view D s).add j out))
        (N ⊗ₖ (Projective.batch (D := fun i : s => D i) T).U b) := by
  have eq := marginal_insert f (tagged T N b) out
  rw [restrict_tagged,tagged_at] at eq
  have factor :
      (fun i : s => tagged T N b i) = (fun i : s => (T i).U (b i)) :=
    funext (tagged_rest T N out b)
  rw [factor] at eq
  exact eq

variable {f} {h : Ready f}

theorem partner (c : h.Circuit j s) (nz : N ≠ 0) :
    ∃ b,star f ⬝ᵥ (kron (tagged T N b) *ᵥ f) ≠ 0 := by
  have onto := h.surjective (view D s) c.outside c.dimension c.dependent
  obtain ⟨b,nz⟩ := batch_test _ N (Projective.batch (D := fun i : s => D i) T) onto nz
  exact ⟨b,by rw [tagged_action f T N c.outside]; exact nz⟩

end Holant.Pauli.Change.Observation

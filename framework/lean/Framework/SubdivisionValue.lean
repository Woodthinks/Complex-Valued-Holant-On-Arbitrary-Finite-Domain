import Framework.Subdivision

/-! Each state assignment extends uniquely over the identity vertices. The subdivision has the same value even when the original vertex set is empty. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Plans


variable {D V E : Type} (F : Alphabet D) {l : V → F.Label} [DecidableEq D]
variable (p : Layout F.degree l E) [Fintype V] [Fintype E]

theorem identified {z : E × Bool → D}
    (h : (wiring (divide F p)).term F.table z Empty.elim≠0) :
    z ∈ Set.range repeatState := by
  refine ⟨fun i => z (i,false),?_⟩
  funext u
  obtain ⟨j,b⟩ := u
  cases b with
  | false => rfl
  | true =>
    have k := (Finset.prod_ne_zero_iff.mp h) (.inr j) (Finset.mem_univ _)
    rw [identity_vertex] at k
    by_contra t
    exact k (ite_eq_right (show z (j,false)≠z (j,true) from t))

theorem divided [DecidableEq E] [Fintype D] :
    (wiring (divide F p)).eval F.table Empty.elim=(wiring p).eval F.table Empty.elim := by
  symm
  apply Fintype.sum_of_injective repeatState repeat_injective
  · intro z k
    by_contra h
    exact k (identified F p h)
  intro z
  symm
  rw [Wiring.term,Fintype.prod_sum_type]
  have one (j : E) : F.table ((wiring (divide F p)).label (.inr j))
      ((wiring (divide F p)).port (repeatState z) Empty.elim (.inr j))=1 := by
    rw [identity_vertex,ite_eq_left (by rfl)]
  rw [Finset.prod_eq_one (s := Finset.univ) (fun j _ => one j),mul_one]
  rfl

end Holant.Framework.Plans

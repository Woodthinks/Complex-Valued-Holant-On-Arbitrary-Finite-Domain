import Framework.Phase
import Framework.Transfer

/-! Reindex every phase port, including both ends of a loop. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace Holant.Framework.Realification
open Bond
open scoped ComplexConjugate

variable {I V E D : Type} {r : I → ℕ} (G : Wiring r V E Empty)
variable (f : (i : I) → (Fin (r i) → D) → ℂ)
variable [Fintype V] [Fintype E] [DecidableEq E] [Fintype D]

def owner (p : E × Bool) := ((ports G).symm p).1

def data (x : E → D) (b : E → Bool × Bool) (p : E × Bool) : D × Bool :=
  (x p.1,if p.2 then (b p.1).2 else (b p.1).1)

def lifted (f : (i : I) → (Fin (r i) → D) → ℂ)
    (i : I) (w : Fin (r i) → D × Bool) : ℂ := rho (f i) w

def edge [DecidableEq D] (w : Wire) : Matrix (D × Bool) (D × Bool) ℂ :=
  Matrix.of fun i j => if i.1 = j.1 then w.matrix i.2 j.2 else 0

def answer [DecidableEq D] (W : E → Wire) :=
  value (weight G (lifted f)) (fun e => edge (W e))

theorem states [DecidableEq D] (W : E → Wire) :
    answer G f W =
      ∑ x : E → D, ∑ b : E → Bool × Bool,
        weight G (lifted f) (data x b) * ∏ e, (W e).matrix (b e).1 (b e).2 := by
  symm
  rw [← Fintype.sum_prod_type']
  let a := fun q : (E → D) × (E → Bool × Bool) => data q.1 q.2
  have inj : Function.Injective a := by
    rintro ⟨x,b⟩ ⟨y,c⟩ h
    refine Prod.ext (funext fun e => congrArg Prod.fst (congrFun h (e,false))) ?_
    exact funext fun e => Prod.ext (congrArg (fun p : D × Bool => p.2) (congrFun h (e,false)))
      (congrArg (fun p : D × Bool => p.2) (congrFun h (e,true)))
  apply Fintype.sum_of_injective a inj
  · intro w hw
    obtain ⟨e,he⟩ : ∃ e, (w (e,false)).1 ≠ (w (e,true)).1 := by
      by_contra! hn
      apply hw
      refine ⟨(fun e => (w (e,false)).1,fun e => ((w (e,false)).2,(w (e,true)).2)),?_⟩
      funext ⟨e,b⟩
      cases b
      · rfl
      · exact Prod.ext (hn e) rfl
    rw [Finset.prod_eq_zero (Finset.mem_univ e) (by simp [edge,he]),mul_zero]
  · intro q
    simp [edge,a,data]

def original (s : V → Bool) (x : E → D) :=
  ∏ i, twist (s i) (f (G.label i) (G.port x Empty.elim i))

def phases (s : V → Bool) (e : E) (b : Bool × Bool) :=
  v (s (owner G (e,false))) b.1 * v (s (owner G (e,true))) b.2

omit [Fintype D] [DecidableEq E] in
theorem group_by_vertex [DecidableEq V] (x : E → D) (b : E → Bool × Bool) :
    weight G (lifted f) (data x b) =
      ∑ s : V → Bool, original G f s x * ∏ e, phases G s e (b e) := by
  classical
  simp only [weight,lifted,expansion]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.prod_mul_distrib]
  congr 1
  · unfold original
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 2
    funext j
    exact (endpoint G x i j).symm
  · let H (p : E × Bool) := v (s (owner G p)) (data x b p).2
    calc
      _ = ∏ p, H (ports G p) := by
        rw [Fintype.prod_sigma]
        simp only [H,owner,Equiv.symm_apply_apply]
      _ = ∏ p, H p := (ports G).prod_comp H
      _ = _ := by
        rw [Fintype.prod_prod_type]
        exact Finset.prod_congr rfl fun e _ => by rw [Fintype.prod_bool,mul_comm]; rfl

def Valid (W : E → Wire) (s : V → Bool) :=
  ∀ e, s (owner G (e,true)) = (W e).next (s (owner G (e,false)))

def multiplier (W : E → Wire) (s : V → Bool) :=
  ∏ e, (W e).phase (s (owner G (e,false)))

omit [Fintype V] in
theorem group_by_edge (W : E → Wire) (s : V → Bool) [Decidable (Valid G W s)] :
    (∑ b : E → Bool × Bool, (∏ e, phases G s e (b e)) *
        ∏ e, (W e).matrix (b e).1 (b e).2) =
      if Valid G W s then multiplier G W s else 0 := by
  classical
  calc
    _ = ∏ e, ∑ c : Bool × Bool, phases G s e c * (W e).matrix c.1 c.2 := by
      rw [Fintype.prod_sum]
      simp only [Finset.prod_mul_distrib]
    _ = _ := by
      simp only [phases,Wire.contract,Fintype.prod_ite_zero,multiplier,Valid]
      congr 1

end Holant.Framework.Realification

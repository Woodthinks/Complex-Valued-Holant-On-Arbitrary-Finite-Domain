import Holant.ScalarBudget
import Holant.ScalarControlled
import Holant.ScalarDegree

/-! Finite local phase palettes from bounded doubled covers. The number
of tested sheets is determined by the local format. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace Holant.Pauli.Sites.Selection
open Matrix Channel Assembly Cook.Directed ClassicalSum
open Many.Local PhaseFlow
attribute [local instance] tupleSort Family.tupleEq
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} [DecidableEq D] {W : N.Selection}

variable {E X : Type} [Fintype E] [DecidableEq E] [Nonempty E] [Fintype X] [Nonempty X]
  {s : E → Σ v,I v} {U : Bool → Type} [∀ b, Fintype (U b)] [∀ b, DecidableEq (U b)]
  {pin : (Σ b, U b) ≃ E × Bool} {Q : ∀ b, U b → Placement C D D}
  {f : ∀ b, (U b → D) → ℂ} {g g₀ : ∀ b, X → (U b → D) → ℂ}

omit [Nonempty E] [Nonempty X] [DecidableEq D] [Fintype X]
  [∀ b, Fintype (U b)] [∀ b, DecidableEq (U b)] in
private theorem doubled_trace_scaled {k : Type} [Field k] {ν : Descent.Place k}
    (phase : X → PhaseFlow.Unit ν)
    {T B Ω : Type} [Fintype B] [Fintype Ω] [DecidableEq Ω]
    {a : ∀ e, X → W.J (s e)} {n : T → Cell (fun _ : Bool => X) → ℕ}
    (F : (PhaseFlow.Local.double a).Cover n B Ω)
    (hg : ∀ b x, g b x = (PhaseFlow.Local.signed phase ⟨b,x⟩).read • g₀ b x)
    (t : T) (b : B) :
    trace (F.pack pin g t b) = (F.cost (PhaseFlow.Local.signed phase) t b).read *
      trace (F.pack pin g₀ t b) := by
  let p := liftPin pin F.edge
  let z := F.graph g₀ t b
  let c (u : Ω × Bool) := (PhaseFlow.Local.signed phase ⟨u.2,F.word t b u.1 u.2⟩).read
  have hprod : F.pack pin g t b = (∏ u, c u) • tensor p z := by
    ext x y
    change (∏ u, g u.2 (F.word t b u.1 u.2) (layout p (x,y) u)) = _
    simp_rw [hg]
    exact Finset.prod_mul_distrib
  rw [hprod,Matrix.trace_smul,smul_eq_mul]
  change (∏ u, c u) * trace (tensor p z) = _
  apply congrArg (· * trace (tensor p z))
  rw [Fintype.prod_prod_type]
  simp only [Network.Cover.cost,PhaseFlow.Unit.read_sum,c]

theorem local_listed_of_doubled_traces {k : Type} [Field k] {ν : Descent.Place k}
    (a : ∀ e, X → W.J (s e)) (phase : X → PhaseFlow.Unit ν)
    (R : (PhaseFlow.Local.double a).Branches pin (fun e => (W.item (s e)).E) f g)
    (H : Physical S) (h : Tied pin (fun e => N.position (s e)) Q)
    (hf : ∀ b, Available (Q b) S (f b))
    (ha : ∀ e, Function.Surjective (a e))
    (hg : ∀ b x, g b x = (PhaseFlow.Local.signed phase ⟨b,x⟩).read • g₀ b x)
    {r u d : ℕ} (hr : Fintype.card E ≤ r) (hu : Fintype.card X ≤ u)
    (hd : ∀ e, Fintype.card (W.J (s e)) ≤ d)
    {M : Set ℂ}
    (hM : ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] [Nonempty Ω],
      Fintype.card Ω ≤ PhaseFlow.Local.width D r u (PhaseFlow.Local.degree r u d).choose →
      ∀ (edge : E → Equiv.Perm Ω) (x : Ω → Bool → X),
        (∀ q e, a e (x (edge e q) true) = a e (x q false)) →
        trace (tensor (liftPin pin edge) (fun z => g₀ z.2 (x z.1 z.2))) ∈ M) :
    PhaseFlow.Local.Listed
      (PhaseFlow.Local.palette M r d (PhaseFlow.Local.degree r u d).choose
        (PhaseFlow.Local.width D r u (PhaseFlow.Local.degree r u d).choose)) a phase := by
  let k₀ := (PhaseFlow.Local.degree r u d).choose
  let w := PhaseFlow.Local.width D r u k₀
  obtain ⟨m,n,hm,hs⟩ := (PhaseFlow.Local.degree r u d).choose_spec E X
    (fun e => W.J (s e)) a hr hu hd
  have : NeZero m := ⟨hs.pos.ne'⟩
  obtain ⟨F⟩ := (PhaseFlow.Local.double a).regular hs.schedule
  have hbase := PhaseFlow.Local.base_size hu hm
  have hcard : Fintype.card (Network.Sheets (Option X) (Fin m)) * Fintype.card E ≤
      PhaseFlow.Local.baseSize u k₀ * r := Nat.mul_le_mul hbase hr
  have htest : Fintype.card (Option X) * Fintype.card (Fin m) ≤ (u+1)*k₀ := by
    rw [Fintype.card_option,Fintype.card_fin]
    exact Nat.mul_le_mul (Nat.add_le_add_right hu 1) hm
  obtain ⟨v,hv,hvbound,hvis⟩ := F.visible_size R hcard htest
  have : NeZero v.n := ⟨hv.ne'⟩
  let Ω := Fin v.n × Network.Sheets (Option X) (Fin m)
  let F' : (PhaseFlow.Local.double a).Cover (PhaseFlow.Local.together n) (Fin m) Ω := F.refineBy v
  have hw : Fintype.card Ω ≤ w := by
    dsimp only [Ω,w,PhaseFlow.Local.width]
    rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul hvbound hbase
  have hc : Fintype.card (Ω × E) ≤ r*w := by
    rw [Fintype.card_prod,Nat.mul_comm r w]
    exact Nat.mul_le_mul hw hr
  let b : Fin m := ⟨0,hs.pos⟩
  obtain ⟨l,hl,hlbound,Y,hY,hYval⟩ := W.controlled F' R H h hf ⟨none,b,hvis none b⟩
  let z : Option X → Fin m → ℂ := fun t b =>
    trace (tensor (liftPin pin F'.edge) (fun u => g₀ u.2 (F'.word t b u.1 u.2)))
  have hfactor (t : Option X) (b : Fin m) :
      trace (F'.pack pin g t b) = (F'.cost (PhaseFlow.Local.signed phase) t b).read * z t b :=
    doubled_trace_scaled phase F' hg t b
  have hz (t : Option X) (b : Fin m) : z t b ≠ 0 :=
    right_ne_zero_of_mul ((hfactor t b) ▸ hvis t b)
  have hlabels : Fintype.card (Tuple W.J (fun q : Ω × E => s q.2)) ≤
      PhaseFlow.Local.points d (r*w) := by
    have hp := PhaseFlow.Local.points_bound (L := fun q : Ω × E => W.J (s q.2))
      (fun q => hd q.2) hc
    exact (le_of_eq (congrArg (@Fintype.card (Tuple W.J (fun q : Ω × E => s q.2)))
      (Subsingleton.elim _ _))).trans hp
  let q := PhaseFlow.Local.points d (r*w)
  let c := PhaseFlow.Local.powerCost d (r*w)
  have hp (t : Option X) (b : Fin m) : z t b ^ l ∈ Palette.products M q := by
    have hmem := hM Ω hw F'.edge (F'.word t b) (F'.paired t b)
    have hlq : Fintype.card (Fin l) ≤ q := by
      rw [Fintype.card_fin]
      exact hlbound.trans hlabels
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      Palette.prod (f := fun _ : Fin l => z t b) hlq (fun _ => hmem)
  have hy (t : Option X) (b : Fin m) : Y (F'.labels t b) =
      (F'.cost (PhaseFlow.Local.signed phase) t b).read ^ l * z t b ^ l :=
    (hYval t b).trans ((congrArg (· ^ l) (hfactor t b)).trans (mul_pow _ _ _))
  have hi : Fintype.card (Fin m) ≤ k₀ := by simpa only [Fintype.card_fin] using hm
  have hj : Fintype.card Ω * (l*c) ≤ w * (q*c) :=
    Nat.mul_le_mul hw (Nat.mul_le_mul (hlbound.trans hlabels) le_rfl)
  have hpow : Scalar.cost (Fintype.card (Tuple W.J (fun z : Ω × E => s z.2))) ^
      Fintype.card (Ω × E) ≤ c := PhaseFlow.Local.power_bound hlabels hc
  change PhaseFlow.Local.Listed
    (Palette.residual (Palette.products (Inv.inv '' (Palette.products M q)) c) k₀ (w * (q*c)))
    a phase
  refine W.local_character F' H hs ha phase hl (fun t b => z t b ^ l) hp
    (fun t b => pow_ne_zero _ (hz t b)) hY hy hi hj ?_
  refine (le_of_eq (congrArg (fun n => Scalar.cost n ^ Fintype.card (Ω × E)) ?_)).trans hpow
  exact congrArg (@Fintype.card (Tuple W.J (fun q : Ω × E => s q.2))) (Subsingleton.elim _ _)

end Holant.Pauli.Sites.Selection

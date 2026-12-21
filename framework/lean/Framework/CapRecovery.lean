import Framework.ActualSystems

/-! Adding or deleting a block of ordered ports. Closing a detached factor multiplies the remaining tensor by one scalar. With a bare wire this scalar is the trace of the test transfer. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Caps
open Matrix Systems

variable {D A B : Type} {F : Alphabet D} [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B]

def applyCap (f : Table D (B ⊕ A)) (g : Table D B) : Table D A :=
  fun x => ∑ z, f (Sum.elim z x)*g z

def plug (G : Diagram F (B ⊕ A)) (H : Diagram F B) : Diagram F A :=
  Glue.rename (Glue.join G (Glue.rename H (Equiv.sumEmpty B Empty).symm)) (Equiv.sumEmpty A Empty)

theorem plugged (G : Diagram F (B ⊕ A)) (H : Diagram F B) :
    (plug G H).eval=applyCap G.eval H.eval := by
  funext x
  rw [plug,Glue.eval_rename,Glue.eval_join]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Glue.eval_rename];rfl

theorem remove (G : Diagram F (B ⊕ A)) (H : Diagram F B) (f : Table D A)
    {c : ℂ} (k : c≠0) (u : applyCap G.eval H.eval=c • f) :
    f=c⁻¹ • (plug G H).eval := by rw [plugged,u,inv_smul_smul₀ k]

omit [DecidableEq D] in
theorem product_cap (g h : Table D B) (f : Table D A) :
    applyCap (product g f) h=(∑ z, g z*h z) • f := by
  funext x
  rw [Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun z _ => mul_right_comm (g z) (f x) (h z)

theorem wire_cap (T : Matrix D D ℂ) (f : Table D A) :
    applyCap (product (toTable 1) f) (toTable T)=T.trace • f := by
  rw [product_cap,← (Equiv.boolArrowEquivProd D).symm.sum_comp,Fintype.sum_prod_type]
  apply congrArg (· • f)
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun x _ => ?_
  change (∑ y, (1 : Matrix D D ℂ) x y*T x y)=T x x
  simp [Matrix.one_apply,ite_mul]

theorem enlarge [Fintype A] {f : Table D A} :
    f ∈ (actual F).val A → product (toTable 1) f ∈ (actual F).val (Bool ⊕ A) :=
  (actual F).property.times (actual F).property.wire

theorem recover [Fintype A] {f : Table D A}
    (u : product (toTable 1) f ∈ (actual F).val (Bool ⊕ A)) (T : Matrix D D ℂ)
    (v : toTable T ∈ (actual F).val Bool) (t : T.trace≠0) :
    f ∈ (actual F).val A := by
  have p : applyCap (product (toTable 1) f) (toTable T) ∈ (actual F).val A := by
    generalize product (toTable 1) f=g at *
    generalize toTable T=h at *
    rcases u with rfl|⟨G,c,rfl⟩
    · left;funext x;simp [applyCap]
    rcases v with rfl|⟨H,d,rfl⟩
    · left;funext x;simp [applyCap]
    right
    refine ⟨plug G H,c*d,?_⟩
    funext x
    rw [plugged,Pi.smul_apply,smul_eq_mul,applyCap,applyCap,Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => mul_mul_mul_comm c _ d _
  have k := (actual F).property.scale T.trace⁻¹ p
  rwa [wire_cap,inv_smul_smul₀ t] at k

theorem paired [Fintype A] [Nonempty D] (f : Table D A) :
    product (toTable 1) f ∈ (actual F).val (Bool ⊕ A) ↔ f ∈ (actual F).val A :=
  ⟨fun u => recover u 1 (actual F).property.wire
    (by rw [trace_one];exact_mod_cast Fintype.card_pos.ne'),enlarge⟩

end Holant.Framework.Caps

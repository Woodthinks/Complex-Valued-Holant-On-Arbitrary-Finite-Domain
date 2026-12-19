import Holant.ChannelFlagBudget

/-!
# Projective reduction of transports

Each arrow and its inverse can be normalized separately in the
integral ring. These normalizations compose along arbitrary walks.
Preserving projective equality requires only the two-by-two minor
equations, so the argument does not clear fresh denominators on paths.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Holant.Channel.Filtration.Link
open Matrix Finset
open scoped Classical
variable {O L K X Y Z : Type} [CommRing O] [Field L] [Field K]
    {φ : O →+* L} {ρ : O →+* K}

def Reads (φ : O →+* L) (ρ : O →+* K) (A : Matrix Y X L) (B : Matrix Y X K) : Prop :=
  ∃ H : Matrix Y X O, ∃ c : L, H.map φ = c • A ∧ H.map ρ = B

variable {A A' : Matrix Y X L} {B B' : Matrix Y X K}

theorem Reads.one [DecidableEq X] : Reads φ ρ (1 : Matrix X X L) 1 :=
  ⟨1,1,by rw [one_smul];exact Matrix.map_one _ (map_zero φ) (map_one φ),
       Matrix.map_one _ (map_zero ρ) (map_one ρ)⟩

theorem Reads.transpose (h : Reads φ ρ A B) : Reads φ ρ Aᵀ Bᵀ := by
  obtain ⟨H,c,hH,hB⟩ := h
  exact ⟨Hᵀ,c,congrArg Matrix.transpose hH,congrArg Matrix.transpose hB⟩

theorem Reads.mul [Fintype Y] {F : Matrix Z Y L} {G : Matrix Z Y K}
    (u : Reads φ ρ F G) (v : Reads φ ρ A B) : Reads φ ρ (F * A) (G * B) := by
  obtain ⟨P,c,hP,hG⟩ := u
  obtain ⟨Q,d,hQ,hB⟩ := v
  refine ⟨P * Q,c*d,?_,?_⟩
  · rw [Matrix.map_mul,hP,hQ,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [Matrix.map_mul,hG,hB]

theorem Reads.minor (hφ : Function.Injective φ)
    (h : Reads φ ρ A B) (k : Reads φ ρ A' B')
    {P : Matrix Y X L} {c d : L} (e : A = c • P) (e' : A' = d • P)
    (i j : Y) (a b : X) :
    B i a * B' j b = B j b * B' i a := by
  obtain ⟨U,l,hU,rfl⟩ := h
  obtain ⟨V,m,hV,rfl⟩ := k
  have t : U i a * V j b = U j b * V i a := by
    apply hφ
    rw [map_mul,map_mul]
    change U.map φ i a * V.map φ j b = U.map φ j b * V.map φ i a
    rw [hU,hV,e,e']
    simp only [Matrix.smul_apply,smul_eq_mul]
    ring
  simpa only [map_mul,Matrix.map_apply] using congrArg ρ t

variable [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

structure Specializes (φ : O →+* L) (ρ : O →+* K) (A : Map L X Y) (B : Map K X Y) : Prop where
  val : Reads φ ρ A.val B.val
  back : Reads φ ρ A.back B.back

namespace Specializes

variable {P Q : Map L X Y} {R S : Map K X Y}

theorem refl : Specializes φ ρ (Map.refl L X) (Map.refl K X) := ⟨.one,.one⟩

theorem inv (h : Specializes φ ρ P R) : Specializes φ ρ P.inv R.inv :=
  ⟨h.back,h.val⟩

theorem comp {A : Map L Y Z} {B : Map K Y Z}
    (h : Specializes φ ρ A B) (k : Specializes φ ρ P R) :
    Specializes φ ρ (A.comp P) (B.comp R) := ⟨h.val.mul k.val,k.back.mul h.back⟩

theorem proportional (hφ : Function.Injective φ)
    (h : Specializes φ ρ P R) (k : Specializes φ ρ Q S)
    {F : Map L X Y} {c d : L} (e : P.val = c • F.val) (e' : Q.val = d • F.val) :
    ∃ z : K, R.val = z • S.val := by
  by_cases hs : ∃ j b,S.val j b ≠ 0
  · obtain ⟨j,b,hb⟩ := hs
    refine ⟨R.val j b / S.val j b,?_⟩
    ext i a
    rw [Matrix.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hb]
    exact h.val.minor hφ k.val e e' i j a b
  have hz : S.val = 0 := by
    ext j b
    exact not_ne_iff.mp (fun he => hs ⟨j,b,he⟩)
  refine ⟨0,?_⟩
  calc
    R.val = R.val * (S.back * S.val) := by rw [S.back_val,Matrix.mul_one]
    _ = _ := by rw [hz,Matrix.mul_zero,Matrix.mul_zero,zero_smul]

end Specializes
end Holant.Channel.Filtration.Link

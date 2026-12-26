import ReturnMap

/-!
# 只在真正翻转的 BC 分量周围留下环和

删掉每个翻转分量内部的边权，从分量到外侧邻点的边改用任意顶点势。
三角面抵消以后，只剩恰有一个翻转顶点的面，贡献是对边权与势差之差。
-/

namespace Xinghan.Flux

open Classical
open Xinghan.Ten (Edge Face sides border)
open Xinghan.Shadow (Seat)
variable {V I : Type} {E : V → V → Prop} {x : Seat → V}

def Surface (E : V → V → Prop) (x : Seat → V) (fs : List (Face V)) :=
  (∀ f ∈ fs, E f.1 f.2.1 ∧ E f.2.1 f.2.2 ∧ E f.2.2 f.1) ∧
  ∃ inside, (fs.flatMap sides).Perm (border x ++ inside ++ inside.map Prod.swap)

theorem surface_iff : Ten.Disk E x ↔ ∃ fs, Surface E x fs := by
  constructor
  · rintro ⟨fs,inside,a,b⟩
    exact ⟨fs,a,inside,b⟩
  · rintro ⟨fs,a,inside,b⟩
    exact ⟨fs,inside,a,b⟩

def field (owner : V → Option I) (W : V → V → Int) (φ : I → V → Int)
    (a b : V) : Int :=
  match owner a, owner b with
  | none, none => W a b
  | some i, none => φ i b
  | none, some i => -φ i a
  | some _, some _ => 0

def residue (owner : V → Option I) (W : V → V → Int) (φ : I → V → Int)
    (a b c : V) : Int :=
  match owner a, owner b, owner c with
  | some i, none, none => W b c - (φ i c - φ i b)
  | _, _, _ => 0

def charge (owner : V → Option I) (W : V → V → Int) (φ : I → V → Int)
    (f : Face V) : Int :=
  residue owner W φ f.1 f.2.1 f.2.2 + residue owner W φ f.2.1 f.2.2 f.1 +
    residue owner W φ f.2.2 f.1 f.2.1

variable {owner : V → Option I} {W : V → V → Int} {φ : I → V → Int}
  {fs : List (Face V)} {a b c : V}

def Coherent (E : V → V → Prop) (owner : V → Option I) :=
  ∀ {a b i j}, E a b → owner a = some i → owner b = some j → i = j

def FlatOutside (E : V → V → Prop) (owner : V → Option I) (W : V → V → Int) :=
  ∀ a b c, E a b → E b c → E c a → owner a = none → owner b = none → owner c = none →
    W a b + W b c + W c a = 0

theorem face_flux (same : Coherent E owner) (flat : FlatOutside E owner W)
    (ab : E a b) (bc : E b c) (ca : E c a) (φ : I → V → Int) :
    field owner W φ a b + field owner W φ b c + field owner W φ c a =
      charge owner W φ (a,b,c) := by
  cases ha : owner a <;> cases hb : owner b <;> cases hc : owner c <;>
    simp only [field,charge,residue,ha,hb,hc]
  · exact (flat a b c ab bc ca ha hb hc).trans (by decide)
  · omega
  · omega
  · rw [same bc hb hc]; omega
  · omega
  · rw [same ca hc ha]; omega
  · rw [same ab ha hb]; omega

theorem sum_tri (h : ∀ f ∈ fs, E f.1 f.2.1 ∧ E f.2.1 f.2.2 ∧ E f.2.2 f.1)
    (same : Coherent E owner) (flat : FlatOutside E owner W) (φ : I → V → Int) :
    ((fs.flatMap sides).map (fun e => field owner W φ e.1 e.2)).sum =
      (fs.map (charge owner W φ)).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨ab,bc,ca⟩ := h f List.mem_cons_self
    rw [List.flatMap_cons,List.map_append,List.sum_append,
      ih (fun g m => h g (List.mem_cons_of_mem _ m)),List.map_cons,List.sum_cons]
    apply congrArg (· + _)
    simpa [sides,Int.add_assoc] using face_flux (a:=f.1) (b:=f.2.1) (c:=f.2.2) (E:=E) (owner:=owner) (W:=W) same flat ab bc ca φ

theorem flux_ten (surface : Surface E x fs)
    (same : Coherent E owner) (flat : FlatOutside E owner W)
    (rim : ∀ j, owner (x j) = none)
    (skew : ∀ a b, W a b = -W b a)
    (outer : ((border x).map (fun e => W e.1 e.2)).sum = 10)
    (φ : I → V → Int) :
    (fs.map (charge owner W φ)).sum = 10 := by
  obtain ⟨faces,inside,order⟩ := surface
  let w := fun e : Edge V => field owner W φ e.1 e.2
  have s : ∀ a b, w (a,b) = -w (b,a) := by
    intro a b
    cases ha : owner a <;> cases hb : owner b <;> simp [w,field,ha,hb] <;> exact skew _ _
  have r : ((border x).map w).sum = 10 := by
    simpa only [border,List.map_cons,List.map_nil,w,field,rim] using outer
  have eq : ((fs.flatMap sides).map w).sum = _ := sum_tri faces same flat φ
  rw [Ten.perm_sum (order.map w),List.map_append,List.sum_append,List.map_append,
      List.sum_append,Ten.sum_opposite w s,r] at eq
  omega


/-- 只看有向三角面的对边。若每个这样的边权都来自相应分量的一份势，
    则所有局部余项消失。 -/
theorem cancels (surface : Surface E x fs) (pot : ∀ a b c i, E a b → E b c → E c a →
    owner a = some i → owner b = none → owner c = none → W b c = φ i c - φ i b) :
    (fs.map (charge owner W φ)).sum = 0 := by
  have zero (a b c) (ab : E a b) (bc : E b c) (ca : E c a) :
      residue owner W φ a b c = 0 := by
    unfold residue
    split
    next i h k m => exact Int.sub_eq_zero.mpr (pot a b c i ab bc ca h k m)
    next => rfl
  apply SignCube.sum_zero
  intro f hf
  obtain ⟨ab,bc,ca⟩ := surface.1 f hf
  unfold charge
  rw [zero _ _ _ ab bc ca,zero _ _ _ bc ca ab,zero _ _ _ ca ab bc]
  rfl

/-- 消去分量对边上的势差以后，必须仍有一个局部回路妨碍积分。 -/
def Integrates (R : V → V → Prop) (W : V → V → Int) :=
  ∃ ψ : V → Int, ∀ b c, R b c → W b c = ψ c - ψ b

/-- 递归剥去叶点的纯空间证书。 -/
inductive Peel {X : Type} : (X → X → Prop) → Prop where
  | empty {R} : (∀ b c, ¬ R b c) → Peel R
  | leaf {R} (u v : X) : u ≠ v → (∀ z, R u z ∨ R z u → z = v) →
      Peel (fun b c => R b c ∧ b ≠ u ∧ c ≠ u) → Peel R

theorem Peel.integrates {R : V → V → Prop} (peel : Peel R)
    (skew : ∀ a b, W a b = - W b a) : Integrates R W := by
  induction peel with
  | empty h => exact ⟨fun _ => 0,fun b c e => (h b c e).elim⟩
  | @leaf R u v ne degree _ ih =>
    obtain ⟨ψ,hψ⟩ := ih
    refine ⟨fun z => if z = u then ψ v - W u v else ψ z,?_⟩
    intro b c e
    by_cases bb : b = u
    · subst b
      have cc := degree c (.inl e)
      subst c
      simp [ne.symm]
      omega
    by_cases cc : c = u
    · subst c
      have bb' := degree b (.inr e)
      subst b
      simp [ne.symm,skew v u]
      omega
    simpa [bb,cc] using hψ b c ⟨e,bb,cc⟩


end Xinghan.Flux

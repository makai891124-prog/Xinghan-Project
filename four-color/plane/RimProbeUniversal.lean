import RimProbePaths

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}


lemma six_map (σ : Hue ≃ Hue) (a b c d e f : Hue) :
    σ ∘ six a b c d e f = six (σ a) (σ b) (σ c) (σ d) (σ e) (σ f) :=
  six_ext rfl rfl rfl rfl rfl rfl

theorem start_edge {P : Six → Prop} (a : Suffix P)
    (lift : ∀ σ : Hue ≃ Hue, ∀ t : Six, P (σ ∘ t) → P t)
    (b c d e : Hue) (k : q1 ≠ b) (l : b ≠ c) (m : c ≠ d) (n : d ≠ e) (o : e ≠ q0) :
    P (six q0 q1 b c d e) := by
  obtain ⟨t2,t3,t4,t5,t0⟩ := a
  by_cases r : b = q0
  case neg =>
    obtain ⟨σ,x,y,z⟩ := shift_third (x:=b) ⟨r,Ne.symm k⟩
    apply lift σ
    rw [six_map,x,y,z]
    exact t2 _ (z ▸ σ.injective.ne l) _ (σ.injective.ne m)
      _ (σ.injective.ne n) (x ▸ σ.injective.ne o)
  subst b
  by_cases s : c = q1
  case neg =>
    obtain ⟨σ,x,y,z⟩ := shift_third (x:=c) ⟨Ne.symm l,s⟩
    apply lift σ
    rw [six_map,x,y,z]
    exact t3 _ (z ▸ σ.injective.ne m) _ (σ.injective.ne n) (x ▸ σ.injective.ne o)
  subst c
  by_cases w : d = q0
  case neg =>
    obtain ⟨σ,x,y,z⟩ := shift_third (x:=d) ⟨w,Ne.symm m⟩
    apply lift σ
    rw [six_map,x,y,z]
    exact t4 _ (z ▸ σ.injective.ne n) (x ▸ σ.injective.ne o)
  subst d
  by_cases g : e = q1
  · exact g.symm ▸ t0
  obtain ⟨σ,x,y,z⟩ := shift_third (x:=e) ⟨o,g⟩
  apply lift σ
  rw [six_map,x,y,z]
  exact t5

theorem all_of_named {P : Six → Prop} (a : Named P)
    (lift : ∀ σ : Hue ≃ Hue, ∀ t : Six, P (σ ∘ t) → P t)
    {t : Six} (n : nearSix t) : P t := by
  obtain ⟨σ,x,y⟩ := name_two _ _ n.1
  apply lift σ
  let s := σ ∘ t
  have v : s = six q0 q1 (s 2) (s 3) (s 4) (s 5) := six_ext x y rfl rfl rfl rfl
  have g : nearSix s := near_relabel σ n
  change P s
  rw [v] at g ⊢
  obtain ⟨_,b,c,d,e,f⟩ := g
  exact start_edge (suffix_of_named a) lift _ _ _ _ b c d e f

/-- Universal count for a sealed double five, on any proper named rim. -/
theorem Patch.intersection (h : Patch E u T) {t : Six} (n : nearSix t) :
    weightAt u T t = (↑(shared t) - 2) * scale u T :=
  all_of_named h.named (fun σ _ => h.lift σ) n

end Frontier

end Xinghan.Plane

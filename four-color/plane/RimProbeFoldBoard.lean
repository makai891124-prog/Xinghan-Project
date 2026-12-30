import RimProbeFoldLine

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b c v w : V} {p q y : Fin 5 → V}
variable {S K U W : Finset V} {f g : V → Hue} {β : Fin 5 → Bool}
variable {B : ℕ → V → Hue} {n : ℕ}


variable {t : Time} {U₀ : V → Stamp} {Q H : ℕ → V → Hue}

def catches (U₀ : V → Stamp) (B : ℕ → V → Hue) :=
  ∀ n a, B n a = q2 → U₀ a (loopTick n)

structure seenAtlas (R : V → V → Prop) (x : V) (U₀ : V → Stamp) : Prop where
  live : ∃ B, markRun R x B ∧ catches U₀ B
  witnessed : ∀ a t, U₀ a t → ∃ B n, markRun R x B ∧ catches U₀ B ∧
      loopTick n = t ∧ B n a = q2

lemma secondMark.catches_all (B : ℕ → V → Hue) : catches (secondMark B) B :=
  fun n _ e => ⟨n,rfl,e⟩

theorem markRun.atlas (e : markRun R x B) : seenAtlas R x (secondMark B) := by
  refine ⟨⟨B,e,secondMark.catches_all B⟩,?_⟩
  rintro a t ⟨n,f,w⟩
  exact ⟨B,n,e,secondMark.catches_all B,f,w⟩

lemma catches.recent (d : catches U₀ B) (f : soonAt B a n) :
    Ten.recent (U₀ a) (loopTick n) := by
  have t (v : Time) (u : secondMark B a v) : U₀ a v := by
    obtain ⟨j,rfl,y⟩ := u
    exact d j _ y
  exact f.fold.imp (t _) (fun h => h.imp (t _) (t _))

theorem seenAtlas.side (k : seenAtlas R x U₀) (e : omitAt R x a b)
    (h : ∀ t, U₀ a t → ¬U₀ b t) : SideMark (U₀ a) (U₀ b) := by
  refine ⟨h,?_,?_,?_⟩
  · intro i
    obtain ⟨B,r,g⟩ := k.live
    have o := (r.meet e i.val).imp g.recent g.recent
    rwa [loopTick.val] at o
  · intro i d
    obtain ⟨B,n,r,g,rfl,y⟩ := k.witnessed _ _ d
    rcases r.meet e (n+1) with (u|u|u)|u
    · exact ((r.sparse e.1 y).1 u).elim
    · exact ((r.sparse e.1 y).2 u).elim
    · exact .inl (by rw [←loopJump]; exact g _ _ u)
    exact .inr (by rw [←tick_succ]; exact g.recent u)
  intro i d
  obtain ⟨B,n,r,g,rfl,y⟩ := k.witnessed _ _ d
  rcases r.meet e (n+2) with (u|u|u)|u
  · exact ((r.sparse e.1 y).2 u).elim
  · exact .inl (by rw [←loopJump]; exact g _ _ u)
  · exact .inr (.inl (by rw [←loopJump]; exact g _ _ u))
  exact .inr (.inr (by rw [←loopJump]; exact g.recent u))
end Frontier

end Xinghan.Plane

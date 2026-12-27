import ThirteenStreamLift

/-! 将任何对整列成立的关系，同时传到一个有净次数的端点对。 -/

namespace Xinghan.Joint.Stream

open Xinghan.Joint.Ordered

open Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K : V → Prop} {h : V → Bool} {W : V → V → Int}

variable {E D : List (V × V)} {T U : V → V → Int} {F L R : Bool → V → Prop} {i : Bool}

theorem pair_count (t : Traffic G x y F L R E D) (e : active E a b)
    (p : Together G F L R a c) (q : Together G F L R b d) :
    flow D c d = -flow E a b := by
  obtain ⟨i,m,n,w⟩ := p
  obtain ⟨j,k,r,g⟩ := q
  have h := tag_eq t.bands (t.step m e).2 (t.bands.inside k)
  subst j
  exact t.correspond m n w e r g

theorem Traffic.pass (t : Traffic G x y F L R E D) (e : active E a b)
    {P : V → V → Prop}
    (law : ∀ u v i l s, L i u → R i u → Strand E u l v → Strand D u s v →
      a ∈ u :: l → b ∈ u :: l → Parallel P (u :: l) (u :: s)) :
    ∃ c d, P a c ∧ P b d ∧ flow D c d = -flow E a b := by
  obtain ⟨u,v,i,l,s,lu,ru,r,h,ma,mb,p⟩ := t.both_lines e
  have z := p.zip (law u v i l s lu ru r h ma mb)
  obtain ⟨c,_,p₁,a₁⟩ := z.has ma
  obtain ⟨d,_,p₂,a₂⟩ := z.has mb
  exact ⟨c,d,a₁,a₂,pair_count t e p₁ p₂⟩

end Xinghan.Joint.Stream

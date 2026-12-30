import SharedWeight

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {A : Reduction.Graph V} {x a b c d e z : V} {f : V → Hue}

structure SixWheel (A : Reduction.Graph V) (x a b c d e z : V) : Prop where
  rim : Reduction.Rim A x [a,b,c,d,e,z]
  ab : (Reduction.cut A x).edge a b
  bc : (Reduction.cut A x).edge b c
  cd : (Reduction.cut A x).edge c d
  de : (Reduction.cut A x).edge d e
  ez : (Reduction.cut A x).edge e z
  za : (Reduction.cut A x).edge z a

lemma turn_hex (k : SixWheel A x a b c d e z) : SixWheel A x b c d e z a := by
  refine ⟨⟨?_,?_⟩,k.bc,k.cd,k.de,k.ez,k.za,k.ab⟩
  · exact (List.nodup_append_comm (l₁:=[a]) (l₂:=[b,c,d,e,z])).mp k.rim.1
  · intro i
    rw [←k.rim.2]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    tauto

theorem flank_hex (k : SixWheel A x a b c d e z) :
    flank A x a z b f ↔ marked (f a) (f b) (f c) (f d) (f e) (f z) := by
  constructor
  · rintro ⟨u,v⟩
    have off (j : V) (hj : j ∈ [b,c,d,e,z]) : f a ≠ f j := by
      have q := u j ((k.rim.2 _).mp (List.mem_cons_of_mem _ hj))
      exact fun t => (List.nodup_cons.mp k.rim.1).1 ((q t.symm) ▸ hj)
    exact ⟨v,off _ (by simp),off _ (by simp),off _ (by simp),off _ (by simp),off _ (by simp)⟩
  · rintro ⟨t,hb,hc,hd,he,hz⟩
    refine ⟨?_,t⟩
    intro j e w
    have m := (k.rim.2 _).mpr e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h|h|h|h|h|h
    · exact h
    · exact False.elim (hb (w.symm.trans (congrArg f h)))
    · exact False.elim (hc (w.symm.trans (congrArg f h)))
    · exact False.elim (hd (w.symm.trans (congrArg f h)))
    · exact False.elim (he (w.symm.trans (congrArg f h)))
    · exact False.elim (hz (w.symm.trans (congrArg f h)))

lemma every_six (k : SixWheel A x a b c d e z) (bad : ¬Boundary.Colorable A.edge)
    (h : Fixed.Good A x f) : FullSix (f a) (f b) (f c) (f d) (f e) (f z) := by
  refine ⟨h _ _ k.ab,h _ _ k.bc,h _ _ k.cd,h _ _ k.de,h _ _ k.ez,h _ _ k.za,?_⟩
  intro i
  by_contra no
  apply bad
  apply Reduction.restore (k:=i) h
  intro j t eq
  have m := (k.rim.2 _).mpr t
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> exact no (by tauto)

end Xinghan.Plane

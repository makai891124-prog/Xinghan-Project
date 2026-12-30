import RimProbeSixRoutes

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}


variable {s r : Fin 6} {t : Six}
variable {R L : V → V → Prop} {x v w y : V} {S K : Finset V} {f : V → Hue}

variable [Fintype V]

theorem same_after_erase (z : CriticalNet R S) (m : v ∈ K)
    (p : ∀ i ∈ K, R x i) (ind : ∀ i ∈ K, ∀ j ∈ K, ¬R i j) :
    ∃ f : V → Hue, Kempe.Proper (omitAt R x) f ∧ ∀ i ∈ K, f i = f v := by
  have t : JoinedCore R x {x} :=
    ⟨Finset.mem_singleton_self _,fun i a => by rw [Finset.mem_singleton.mp a]⟩
  have d := t.expand (B:=K) (fun i q => ⟨x,Finset.mem_singleton_self _,p i q⟩)
  have e := p v m
  obtain ⟨a,b⟩ := z.names _ _ e
  obtain ⟨f,ok⟩ := d.smaller z a b (Finset.mem_union_right _ m) (z.simple.diff _ _ e)
  refine ⟨f ∘ gather x ({x} ∪ K),?_,?_⟩
  · intro i j r
    have s : outOf R {x} i j :=
      ⟨r.2.2,fun v => r.1 (Finset.mem_singleton.mp v),fun v => r.2.1 (Finset.mem_singleton.mp v)⟩
    exact ok ⟨gather_different t ind z.simple s,i,j,r.2.2,rfl,rfl⟩
  intro i q
  simp only [comp_apply,here_gather x ({x} ∪ K) (Finset.mem_union_right _ q),
    here_gather x ({x} ∪ K) (Finset.mem_union_right _ m)]

theorem FullFan.force_triple (h : FullFan R x u) (z : CriticalNet R S) :
    0 < weightAt u (holes R x) tripleCode := by
  let I := ({0,2,4} : Finset (Fin 6))
  let B := I.image u
  have mem (i : Fin 6) (q : i ∈ I) : u i ∈ B := Finset.mem_image.mpr ⟨i,q,rfl⟩
  have a (v) (t : v ∈ B) : R x v := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp t
    exact h.spoke _
  have ind (v) (q : v ∈ B) (w) (t : w ∈ B) : ¬ R v w := by
    obtain ⟨i,g,rfl⟩ := Finset.mem_image.mp q
    obtain ⟨j,k,rfl⟩ := Finset.mem_image.mp t
    intro e
    have m : ∀ i ∈ I, ∀ j ∈ I, j ≠ i-1 ∧ j ≠ i+1 := by unfold I;decide
    exact (h.close_six z (h.spoke _) e).elim
      (h.inj.ne (m i g j k).1) (h.inj.ne (m i g j k).2)
  obtain ⟨f,r,k⟩ := same_after_erase z (mem 0 (by unfold I;decide)) a ind
  exact (h.six_holes z).from_triple (rim_rows.mpr r)
    (k _ (mem 2 (by unfold I;decide))).symm (k _ (mem 4 (by unfold I;decide))).symm

end Frontier

end Xinghan.Plane

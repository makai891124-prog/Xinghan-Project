import SeamPin
import SeamFibre
import SeamPeel

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

namespace Palette

variable {n : ℕ} {K : Type} [Field K] (p : Palette K)
variable {m k : ℕ}
open Classical

def Determined (f : Table K n) (x : Word n) (B : Finset (Fin n)) :=
  ∀ u, f u ≠ 0 → (∀ i ∈ B, u i = x i) → u = x

theorem sparse (B : Finset (Fin n)) (x : Word n) (f : Table K n)
    (hx : f x ≠ 0) (h : Determined f x B) :
    ∃ d, p.moment f d ≠ 0 ∧ (∀ i, i ∉ B → d i = 0) ∧
      ∀ i ∈ B, SmallAt f i → (d i).val ≤ 1 := by
  induction B using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨fun _ => 0,?_,fun _ _ => rfl,fun i hi => (Finset.notMem_empty i hi).elim⟩
    rw [moment,Fintype.sum_eq_single x]
    · exact mul_ne_zero hx (p.mark_ne _ _)
    · intro u hu
      have hz : f u = 0 := by
        by_contra h'
        exact hu (h u h' (by simp))
      rw [hz,zero_mul]
  | @insert i B hi ih =>
    let g := fixColour f i (x i)
    have hg (u : Word n) (hu : g u ≠ 0) : f u ≠ 0 ∧ u i = x i := by
      by_cases he : u i = x i
      · exact ⟨by simpa [g,fixColour,he] using hu,he⟩
      · simp [g,fixColour,he] at hu
    have hgx : g x ≠ 0 := by simpa [g,fixColour] using hx
    have hm : Determined g x B := by
      intro u hu ha
      apply h u (hg u hu).1
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact (hg u hu).2
      · exact ha j hj
    obtain ⟨d,hd,hout,hon⟩ := ih g hgx hm
    have hsm (j : Fin n) (hj : j ∈ B) (hs : SmallAt f j) : (d j).val ≤ 1 := by
      obtain ⟨b,hb⟩ := hs
      exact hon j hj ⟨b,fun u hu => hb u (hg u hu).1⟩
    have pick : ∃ e, p.moment f e ≠ 0 ∧ (∀ j, j ≠ i → e j = d j) ∧
        (SmallAt f i → (e i).val ≤ 1) := by
      by_cases hs : SmallAt f i
      · rcases p.one_cost hs (x i) d hd with he|he
        · exact ⟨d,he,fun _ _ => rfl,fun _ => by rw [hout i hi]; decide⟩
        · exact ⟨bump d i,he,fun _ hj => Function.update_of_ne hj _ _,
            fun _ => by rw [bump,Function.update_self,hout i hi]; decide⟩
      · rcases p.two_cost f i (x i) d hd with he|he|he
        · exact ⟨d,he,fun _ _ => rfl, fun hn => (hs hn).elim⟩
        · exact ⟨bump d i,he,fun _ hj => Function.update_of_ne hj _ _, fun hn => (hs hn).elim⟩
        · exact ⟨bump (bump d i) i,he,fun j hj => by simp [bump,hj], fun hn => (hs hn).elim⟩
    obtain ⟨e,he,hoff,hei⟩ := pick
    refine ⟨e,he,?_,?_⟩
    · intro j hj
      rw [Finset.mem_insert,not_or] at hj
      rw [hoff j hj.1,hout j hj.2]
    · intro j hj hs
      by_cases heq : j = i
      · subst j; exact hei hs
      · rw [hoff j heq]
        exact hsm j ((Finset.mem_insert.mp hj).resolve_left heq) hs

def outlet (s : Side n m) (t : Side n k) (B : Finset (Fin n)) (d : Word n) : Prop :=
  (∀ i, i ∉ B → d i = 0) ∧
    ∀ i ∈ B, s.anchored i ∨ t.anchored i → (d i).val ≤ 1

/-- Flexible internal controls. Keep dots only on the chosen feedback edges.
    Each one touching any fixed interior needs at most a single dot. -/
theorem feedback (s : Side n m) (t : Side n k) (B : Finset (Fin n)) (hb : s.breaks t B) :
    (∃ x y z, s.Proper x y ∧ t.Proper x z) ↔
      ∃ a b d, outlet s t B d ∧ p.reading s t a b d ≠ 0 := by
  constructor
  · rintro ⟨x,y,z,hx⟩
    let f := fibre (K := K) s t y z
    have hf (u : Word n) : f u ≠ 0 ↔ s.Proper u y ∧ t.Proper u z := by simp [f,fibre]
    have hd : Determined f x B :=
      fun u hu => Side.forest_forces hb hx ((hf u).mp hu)
    obtain ⟨d,hd',hout,hon⟩ := p.sparse B x f ((hf x).mpr hx) hd
    obtain ⟨a,b,hr⟩ := (p.fibre_test s t d).mpr ⟨y,z,hd'⟩
    refine ⟨a,b,d,⟨hout,?_⟩,hr⟩
    intro i hi h
    apply hon i hi
    rcases h with h|h
    · obtain ⟨c,hc⟩ := Side.fixed_ban h y
      exact ⟨c,fun u hu => hc u ((hf u).mp hu).1⟩
    · obtain ⟨c,hc⟩ := Side.fixed_ban h z
      exact ⟨c,fun u hu => hc u ((hf u).mp hu).2⟩
  · rintro ⟨a,b,d,_,h⟩
    obtain ⟨y,z,hd⟩ := (p.fibre_test s t d).mp ⟨a,b,h⟩
    obtain ⟨x,hx⟩ := (p.any_moment _).mp ⟨d,hd⟩
    exact ⟨x,y,z,by simpa [fibre] using hx⟩

theorem seam_free (s : Side n m) (t : Side n k) (h : s.breaks t ∅) :
    (∃ x y z, s.Proper x y ∧ t.Proper x z) ↔
      ∃ a b, p.reading s t a b (fun _ => 0) ≠ 0 := by
  rw [p.feedback s t ∅ h]
  constructor
  · rintro ⟨a,b,d,ho,hd⟩
    have : d = fun _ => 0 := funext fun j => ho.1 j (Finset.notMem_empty _)
    exact ⟨a,b,this ▸ hd⟩
  · rintro ⟨a,b,hb⟩
    exact ⟨a,b,fun _ => 0,by simp [outlet],hb⟩

end Palette
end Xinghan.Boundary

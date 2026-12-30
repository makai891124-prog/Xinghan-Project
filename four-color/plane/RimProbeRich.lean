import RimProbeSpare

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

variable {a b c d : Ink} {t u : List Ink}

variable {p q : Probe}

lemma ear_set (a b c : Ink) (r : List Ink) :
    (a :: b :: c :: r).toFinset = insert b (a :: c :: r).toFinset := by
  ext x
  simp only [List.mem_toFinset,List.mem_cons,Finset.mem_insert]
  tauto

lemma fold_set (a b : Ink) (r : List Ink) :
    (a :: b :: a :: r).toFinset = insert b (a :: r).toFinset := by
  ext x
  simp only [List.mem_toFinset,List.mem_cons,Finset.mem_insert]
  tauto

lemma rich (h : Simple p) : ∃ t, reads p t ∧ Score t := by
  induction p with
  | pair =>
    refine ⟨[0,1],⟨?_,rfl⟩,Or.inr ?_⟩
    · simp [proper,links]
    decide
  | tri =>
    refine ⟨[0,1,2],⟨?_,rfl⟩,Or.inr ?_⟩
    · simp [proper,links]
    decide
  | rotate p ih =>
    obtain ⟨t,k,s⟩ := ih h
    exact ⟨turn t,⟨t,k,rfl⟩,by rw [Score,turn_set,turn_size];exact s⟩
  | ear p ih =>
    obtain ⟨t,k,s⟩ := ih h
    obtain ⟨a,c,r,rfl⟩ := two_items k.sound.1
    obtain ⟨b,i,j,q⟩ := fresh (t:=a::c::r) (a:=a) (c:=c) (by simp) (by simp)
    exact ⟨_,⟨a,b,c,r,rfl,i,j,k⟩,s.step (by simp) (ear_set a b c r) q⟩
  | fold p ih =>
    obtain ⟨t,k,s⟩ := ih h
    obtain ⟨a,c,r,rfl⟩ := two_items k.sound.1
    obtain ⟨b,i,_,q⟩ := fresh (t:=a::c::r) (a:=a) (c:=a) (by simp) (by simp)
    exact ⟨_,⟨a,b,c::r,rfl,i,k⟩,s.step le_rfl (fold_set a b _) q⟩
  | swap => exact h.elim

def room (t : List Ink) := ∃ x, x ∉ t
def every (n : ℕ) (t : List Ink) := t.length = n ∧ proper t ∧ ¬room t

theorem rich_all {n : ℕ} (b : 5 ≤ n) (h : Simple p) (w : p.size = n) :
    ∃ t, every n t ∧ reads p t := by
  obtain ⟨t,k,s⟩ := rich h
  have l := k.sound.2.trans w
  refine ⟨t,⟨l,k.sound.1,?_⟩,k⟩
  rintro ⟨x,r⟩
  have e : t.toFinset ≠ Finset.univ :=
    fun y => r (List.mem_toFinset.mp (y.symm ▸ Finset.mem_univ x))
  have j := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr e)
  simp [Ink] at j
  unfold Score at s
  omega

end Frontier

end Xinghan.Plane

import FifteenCensusDialog

/-!
不要求第九轮一定见亮时，只需要知道先问 11 再问 4 后仍然全灭的人数。前八轮无法看见同时加上四张特殊卷的变化。
-/
namespace Xinghan.Marked.Listen.Hear.Census

open Faces
variable {n m k i j a b d : Nat} {l L T : List Border}
variable {P R : List (List Border)} {e : Border} {F G : Paint}
variable {X Y : Crowd} {p q : Nat → Bool}

def lastTwo := [rim 11,rim 4]
def half := eight++[lastTwo]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
theorem partial_ok : check half 1 extraWeights=true := by decide +kernel

theorem spare (v : Agree d eight X Y) (w : left X lastTwo%d=left Y lastTwo%d) :
    ∀ i<31,X i%d=Y i%d := by
  apply unit (certify partial_ok)
  refine ⟨v.1,?_⟩
  intro l z n
  rcases List.mem_append.mp z with t|t
  · exact v.2 _ t n
  have h : l=lastTwo := List.mem_singleton.mp t
  rw [h]
  match n with
  | 0 => exact v.1
  | 1 =>
    have k : [rim 11,rim 1,rim 6,rim 5,rim 0]∈eight := by decide +kernel
    exact v.2 _ k 1
  | m+2 => rw [List.take_of_length_le (by change 2≤m+2; omega : lastTwo.length≤m+2)];exact w

theorem cheap (l : List Border) (a : l∈eight) : price l=143 := by
  have z : price l∈eight.map price := List.mem_map.mpr ⟨l,a,rfl⟩
  rw [first_prices] at z; simpa using z

theorem indistinguishable (X : Crowd) : Agree 2 eight X (plus X fourMasks) := by
  have k (l : List Border) (z : left fourMasks l%2=0) :
      left X l%2=left (plus X fourMasks) l%2 := by
    rw [join,← Nat.add_mod_mod,z,Nat.add_zero]
  exact ⟨k [] rfl,fun l a n =>
    k _ (blind (complete real_eight l a) (by rw [cheap l a];decide) n)⟩

end Xinghan.Marked.Listen.Hear.Census

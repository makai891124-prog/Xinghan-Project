import FifteenWindowSeam

/-!
允许至多 n 次变化。若单独确定目标至少要 r+1 轮，则至少需要 r(n+1)+1 轮。额外费用是每轮标准价超过 143 的那部分。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Window

open Faces
variable {a b c e : Route} {L M N R P S T U : Schedule} {X Y Z : Crowd}
variable {n m k i j d r : Nat}

def span (r n : Nat) := r*(n+1)+1
def Width (d : Nat) (X : Crowd) (r : Nat) := ∀ L,Pins d X L → r+1≤L.length

theorem lower (v : Width d X r) (a : Safe d X (n+1) L) : span r n≤L.length := by
  induction n generalizing L with
  | zero => simpa [span] using v L (tight (last a)).2
  | succ n ih =>
    obtain ⟨P,e,S,rfl,b,c⟩ := must_cut a
    have w := v _ b
    have y := ih c
    simp only [span,Nat.mul_succ,List.length_append,List.length_cons,List.length_nil] at w y ⊢
    omega

theorem nonempty (u : Safe d X (k+1) L) : L≠[] := (tight (last u)).1

def excess (L : Schedule) := bill L-143*(L.length:Int)

theorem apart (L S : Schedule) : excess (L++S)=excess L+excess S := by
  simp only [excess,bill,List.map_append,List.sum_append,List.length_append,Int.natCast_add]
  omega

theorem nonnegative (u : proper L) : 0≤excess L :=
  Int.sub_nonneg_of_le (base_cost u)

theorem proper_both : proper (P++S) ↔ proper P ∧ proper S := by
  constructor
  · intro t
    exact ⟨fun _ w => t _ (List.mem_append_left _ w),fun _ w => t _ (List.mem_append_right _ w)⟩
  rintro ⟨g,h⟩ a r
  exact (List.mem_append.mp r).elim (g a) (h a)

theorem odd_count (u : 0<d) (v : d%2=0) (a : Pins d X L) (h : proper L) :
    6≤excess L := by
  have t := anywhere u a
  have g : Reads (d/2*2) L := by rwa [show d/2*2=d by omega]
  have k := reduce_mod (by omega : 0<d/2) g
  obtain ⟨l,b,s⟩ := exceptional h k
  have := extra_cost h b s
  unfold excess
  omega

theorem mod_two (u : 0<d) (v : d%2=0) (X : Crowd) : Width d X 8 := by
  intro L a
  exact (even_nine u v).2.2 _ (anywhere u a)

theorem mod_many (u : 1<d) (X : Crowd) : Width d X 7 :=
  fun _ a => count_lower u (anywhere (by omega) a)

theorem room (h : Rich X) : Width 0 X 7 := fun _ => adaptive_exact h

end Xinghan.Marked.Listen.Hear.Census.Window

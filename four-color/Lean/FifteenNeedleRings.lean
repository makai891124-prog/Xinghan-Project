import FifteenNeedleData
import FifteenLatitudeIntegral

/-!
输入奇数圈长 n≥3 与层数 k+1。默认从第零列开始逐层斜移，不读合法着色。其余标记都落在居中边上，第一圈指定边只放一个点。直接计算会很慢，这里证明的是有限算法的正确性。
-/
namespace Xinghan.Marked.Needle

open Xinghan.Reduction Xinghan.Joint
open Xinghan.Ten (Edge)
open Latitude (allSites faces rootA rootB Path changed)
variable {n k : Nat} {c : Nat → Fin n}

def rings (n k : Nat) := stars (allSites n (k+1)) (faces n k)
def seam (k : Nat) (c : Nat → Fin n) :=
  table (allSites n (k+1)) (faces n k) (Meeting.sides (changed c))
def tip (k : Nat) (c : Nat → Fin n) :=
  idEdge (allSites n (k+1)) (rootA k c) (rootB k c)
def generate (k : Nat) (c : Nat → Fin n) := mark (rings n k) (seam k c) (tip k c)

theorem ring_signal (h : 2≤n) (o : n%2=1) (m : Path c (k+1)) :
    Signal (rings n k) (seam k c) (tip k c) := by
  have a := Latitude.full h o m (false,false)
  have u := Meeting.symmetric_of_split a.1
  have f : CyclicFace (faces n k) (rootA k c) (rootB k c) .north :=
    Meeting.spin (Latitude.cap k (c 0))
  have e : Latitude.outer h c k (rootA k c) (rootB k c) := by
    obtain ⟨l,r⟩ := Latitude.roots h k c
    exact ⟨(Gauge.tri_edges (Latitude.real h k) f).1,by simp [Meeting.sides,l,r]⟩
  exact run (Latitude.covers h (k+1)) (Latitude.real h k) (Latitude.exact h k) u
    (Meeting.required a (Latitude.real h k)) ((Meeting.no_odd u).mpr ⟨_,a.2⟩)
    f e.2 (fun _ _ t => Latitude.together o m e t)

theorem keep_tip (h : 3≤n) (o : n%2=1) (m : Path c (k+1)) :
    score (Latitude.web n k) (generate k c) = 1 ∧ generate k c (tip k c) = .a ∧
    onlyOn (tip k c :: seam k c) (generate k c) := by
  have g : rings n k = Latitude.web n k := stars_eq _ _
  rw [← g]
  exact (ring_signal (by omega) o m).2

def automatic (h : 3≤n) (k : Nat) := generate k (Latitude.diagonal (⟨0,by omega⟩ : Fin n))

theorem from_dimensions (h : 3≤n) (o : n%2=1) (k : Nat) :
    score (Latitude.web n k) (automatic h k) = 1 :=
  (keep_tip h o (Latitude.diagonal_path _ _)).1

end Xinghan.Marked.Needle

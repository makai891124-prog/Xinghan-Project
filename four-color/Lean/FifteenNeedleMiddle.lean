import FifteenNeedleRelease
import FifteenMeetingTrace

/-!
把面表上居中与偏移的区别送回无向边名。正反使用同一个名字，居中表由实际出现的边筛选。
-/
namespace Xinghan.Marked.Needle

open Xinghan.Reduction Xinghan.Joint
open Xinghan.Ten (Face Edge)
open Meeting (Centered Symmetric Link Fits spin Side)

variable {S : Type} [DecidableEq S] {G : Graph S} {s : List S} {fs : List (Face S)}
  {v : S → S → Bool} {i j k a b : S} {x y : Edge S → P}

noncomputable def middle (s : List S) (fs : List (Face S)) (v : S → S → Bool) :=
  (names (dual s fs)).filter fun e => !(v e.1 e.2)

theorem seen (s : List S) (t : CyclicFace fs i j k) :
    key s i j ∈ names (dual s fs) := by
  rw [names,mem_dedup]
  have h (a b c : S) (m : (a,b,c) ∈ fs) : dualStar s (a,b,c) ∈ dual s fs :=
    List.mem_map.mpr ⟨_,m,rfl⟩
  rcases t with m|m|m
  · exact hit_mem (h _ _ _ m) (.inl rfl)
  · exact hit_mem (h _ _ _ m) (.inr (.inr rfl))
  exact hit_mem (h _ _ _ m) (.inr (.inl rfl))

omit [DecidableEq S] in
theorem used (e : Edge S) (t : e ∈ edges (dual s fs)) :
    ∃ i j k, CyclicFace fs i j k ∧ e = key s i j := by
  induction fs with
  | nil => simp [dual,edges] at t
  | cons a fs ih =>
    rcases a with ⟨i,j,k⟩
    change e ∈ key s i j :: key s j k :: key s k i :: edges (dual s fs) at t
    simp only [List.mem_cons] at t
    have a : CyclicFace ((i,j,k)::fs) i j k := .inl List.mem_cons_self
    rcases t with m|m|m|m
    · exact ⟨_,_,_,a,m⟩
    · exact ⟨_,_,_,spin a,m⟩
    · exact ⟨_,_,_,spin (spin a),m⟩
    obtain ⟨x,y,z,u,q⟩ := ih m
    exact ⟨x,y,z,by unfold CyclicFace at *; simp only [List.mem_cons]; grind only,q⟩

theorem middle_key (r : Eliminate.validFaces G fs) (u : Symmetric G v)
    (s : List S) (t : CyclicFace fs i j k) :
    key s i j ∈ middle s fs v ↔ v i j=false := by
  rw [middle,List.mem_filter,and_iff_right (seen s t)]
  have p := u _ _ (Gauge.tri_edges r t).1
  unfold key
  split <;> simp [p]


theorem no_center (r : Eliminate.validFaces G fs) (u : Symmetric G v)
    (m : Centered fs v) (s : List S) (t : CyclicFace fs i j k) (y : v i j=true) :
    off (dual s fs) (middle s fs v) (key s i j) := by
  intro c p f
  obtain ⟨d,_,h⟩ := cyclic_proper p t
  rcases m _ _ _ t with ⟨b,_,_⟩|⟨_,b,_⟩|⟨_,_,b⟩
  · rw [b] at y; contradiction
  · exact fun e => d (e.trans (f _ ((middle_key r u s (spin t)).mpr b)).symm)
  exact fun e => h ((f _ ((middle_key r u s (spin (spin t))).mpr b)).trans e.symm)

theorem cancel_right {l r d : P} (t : l+d=r+d) : l=r := by
  have k := congrArg (· + -d) t
  simpa only [assocp,pn,zp] using k

theorem force_pair {x y u l r w : P} (h : distinct x y u)
    (k : distinct l r w) (e : u=w) : (x=l ↔ y=r) := by
  obtain ⟨i,_⟩ := (split_iff ..).mp h
  obtain ⟨j,_⟩ := (split_iff ..).mp k
  rw [e] at i
  have t := cancel_right (i.trans j.symm)
  constructor
  · intro q
    rw [q,addp l,addp l] at t
    exact cancel_right t
  intro q
  rw [q] at t
  exact cancel_right t

end Xinghan.Marked.Needle

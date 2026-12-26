import CheckMove
import Cuts

/-!
# CK 型循环的一段基本轨道
参照 A Heuristic for 4-Colouring a Planar Graph (2003), §3, Lemma 3.1。
只给出四次实际交换的路径和闭合性证明，随后用旋转等变性处理任意时长。
-/

namespace Xinghan.Corona

open Xinghan.Kempe (Link Two Walk switchAt)

def stage2 (i : V) : Color :=
  match i.val with
  | 2 | 5 | 8 | 11 => (false,false)
  | 1 | 3 | 9 | 15 => (false,true)
  | 0 | 7 | 10 | 13 => (true,false)
  | _ => (true,true)

def stage3 (i : V) : Color :=
  match i.val with
  | 2 | 5 | 8 | 11 => (false,false)
  | 3 | 6 | 9 | 15 => (false,true)
  | 0 | 7 | 10 | 13 => (true,false)
  | _ => (true,true)

def inv (i : V) := rot (rot (rot (rot i)))

theorem inv_rot (i : V) : inv (rot i) = i := rot_five i
theorem rot_inv (i : V) : rot (inv i) = i := rot_five i

structure Frame where
  c : V → Color
  p : V
  q : V
  r : V
  s : V
  t : V

def f0 : Frame := ⟨initial,0,1,2,3,4⟩
def f1 : Frame := ⟨stage1,3,4,0,1,2⟩
def f2 : Frame := ⟨stage2,1,2,3,4,0⟩
def f3 : Frame := ⟨stage3,4,0,1,2,3⟩

/-- 位置相对上一步向前移动三格，并且调用的是当前真实连通分量。 -/
noncomputable def advance (z : Frame) : Frame :=
  ⟨switchAt E z.c (z.c z.p) (z.c z.s) z.p,z.s,z.t,z.p,z.q,z.r⟩

def spin (z : Frame) : Frame :=
  ⟨z.c ∘ inv,rot z.p,rot z.q,rot z.r,rot z.s,rot z.t⟩

theorem update0 : advance f0 = f1 := by
  change Frame.mk (switchAt E initial (false,false) (true,false) 0) 3 4 0 1 2 = f1
  rw [first_move]
  rfl

theorem update1 : advance f1 = f2 := by
  have step : switchAt E stage1 (true,false) (false,true) 3 = stage2 := by
    apply exact_move _ _ _ _ [7]
    all_goals decide
  exact congrArg (fun c => Frame.mk c 1 2 3 4 0) step

theorem update2 : advance f2 = f3 := by
  have step : switchAt E stage2 (false,true) (true,true) 1 = stage3 := by
    apply exact_move _ _ _ _ [6]
    all_goals decide
  exact congrArg (fun c => Frame.mk c 4 0 1 2 3) step

theorem update3 : advance f3 = spin f0 := by
  have step : switchAt E stage3 (true,true) (false,false) 4 = initial ∘ inv := by
    apply exact_move _ _ _ _ [8,12,11]
    all_goals decide
  exact congrArg (fun c => Frame.mk c 2 3 4 0 1) step

/-- 给定两条实路，加上五圈已有边，推出全部六个色对受阻。 -/
theorem six_paths (z : Frame)
    (rimAll : rim z.p ∧ rim z.q ∧ rim z.r ∧ rim z.s ∧ rim z.t)
    (ring : E z.p z.q ∧ E z.q z.r ∧ E z.r z.s ∧ E z.s z.t ∧ E z.t z.p)
    (d : Kempe.Distinct z.c z.p z.q z.s z.t)
    (rep : z.c z.r = z.c z.p) (qs qt : List V)
    (cs : strand z.c (z.c z.q) (z.c z.s) z.q qs = true) (ms : z.s ∈ qs)
    (ct : strand z.c (z.c z.q) (z.c z.t) z.q qt = true) (mt : z.t ∈ qt) :
    Cuts.Six E rim z.c := by
  obtain ⟨pq,qr,rs,st,tp⟩ := ring
  obtain ⟨p,q,r,s,t⟩ := rimAll
  have cycle : Kempe.Rim E z.p z.q z.r z.s z.t :=
    ⟨.inl pq,.inl qr,.inl rs,.inl st,.inl tp⟩
  have cover : ∀ i, Kempe.FiveN z.p z.q z.r z.s z.t i → rim i := by
    rintro i ((rfl|rfl|rfl|rfl)|rfl) <;> assumption
  intro a b ab
  obtain ⟨x,y,hx,hy,ax,by',path⟩ := Kempe.five_all_blocked cycle d rep
    (strand_reach _ _ _ _ _ cs _ (.tail _ ms)) (strand_reach _ _ _ _ _ ct _ (.tail _ mt)) ab
  exact ⟨x,y,cover x hx,cover y hy,ax,by',path⟩

theorem blocked0 : Cuts.Six E rim f0.c := by
  apply six_paths f0 _ _ _ _ [5,9,13,15,11,7,3] [6,7,12,15,14,9,4]
  all_goals first | decide | constructor <;> decide

theorem blocked1 : Cuts.Six E rim f1.c := by
  apply six_paths f1 _ _ _ _ [9,14,15,12,7,6,1] [8,12,11,6,2]
  all_goals first | decide | constructor <;> decide

theorem blocked2 : Cuts.Six E rim f2.c := by
  apply six_paths f2 _ _ _ _ [6,11,12,8,4] [7,11,10,5,0]
  all_goals first | decide | constructor <;> decide

theorem blocked3 : Cuts.Six E rim f3.c := by
  apply six_paths f3 _ _ _ _ [5,10,11,7,2] [9,13,15,10,6,7,3]
  all_goals first | decide | constructor <;> decide

theorem map_link {c d : V → Color} (g : V → V)
    (edges : ∀ i j, E i j → E (g i) (g j)) (colors : ∀ i, d (g i) = c i)
    {a b i j} (path : Link E c a b i j) : Link E d a b (g i) (g j) := by
  have two (k) (h : Two c a b k) : Two d a b (g k) := by rwa [Two,colors]
  induction path with
  | start h => exact .start (two _ h)
  | step _ e h ih => exact ih.step (e.imp (edges _ _) (edges _ _)) (two _ h)

theorem spin_link (c : V → Color) (a b : Color) (i j : V) :
    Link E (c ∘ inv) a b (rot i) (rot j) ↔ Link E c a b i j := by
  constructor
  · intro h
    have he (u v) : E u v → E (inv u) (inv v) := by
      rw [← rot_edge (inv u) (inv v),rot_inv,rot_inv]
      exact id
    have back := map_link (d := c) inv he (fun _ => rfl) h
    rwa [inv_rot,inv_rot] at back
  · exact map_link (c := c) (d := c ∘ inv) rot (fun u v => (rot_edge u v).mpr) (fun k => congrArg c (inv_rot k))

theorem spin_switch (c : V → Color) (a b : Color) (i : V) :
    switchAt E (c ∘ inv) a b (rot i) = switchAt E c a b i ∘ inv := by
  funext j
  obtain ⟨k,rfl⟩ := rot_onto j
  rw [Function.comp_apply,inv_rot]
  unfold switchAt
  by_cases h : Link E c a b i k
  · rw [Kempe.paint_in ((spin_link c a b i k).mpr h),Kempe.paint_in h,
      Function.comp_apply,inv_rot]
  · rw [Kempe.paint_out (mt (spin_link c a b i k).mp h),Kempe.paint_out h,
      Function.comp_apply,inv_rot]

theorem advance_spin (z : Frame) : advance (spin z) = spin (advance z) := by
  simp only [advance,spin,Function.comp_apply,inv_rot,spin_switch]

theorem spin_blocked (z : Frame) (h : Cuts.Six E rim z.c) : Cuts.Six E rim (spin z).c := by
  intro a b ne
  obtain ⟨u,v,mu,mv,au,bv,path⟩ := h a b ne
  exact ⟨_,_,(rot_rim u).mpr mu,(rot_rim v).mpr mv,(congrArg z.c (inv_rot u)).trans au,
    (congrArg z.c (inv_rot v)).trans bv,(spin_link _ _ _ _ _).mpr path⟩

theorem spin_five (z : Frame) : spin (spin (spin (spin (spin z)))) = z := by
  have cancel (i) : inv (inv (inv (inv (inv i)))) = i := by
    change rot (rot (rot (rot (inv (inv (inv (inv i))))))) = i
    rw [rot_inv,rot_inv,rot_inv,rot_inv]
  have ce : ((((z.c ∘ inv) ∘ inv) ∘ inv) ∘ inv) ∘ inv = z.c := by
    funext i
    simp only [Function.comp_apply,cancel]
  simp only [spin,ce,rot_five]

end Xinghan.Corona

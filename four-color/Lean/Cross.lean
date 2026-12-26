import Reduction

/-!
# 轮辐间的不交叉性

只使用禁 K₅ 子式的定义。路径无需简单，收缩到起点的集合随行走增长；
第二次来访一个已经收进去的点，不再缩边。
-/

namespace Xinghan.Reduction

variable {V : Type} {G H : Graph V} {S A B : V → Prop} {v p q r s t x y z : V}

/-- S 被收缩到 x。外部边不丢，所有穿出 S 的边仍从 x 伸出。 -/
structure Folded (G H : Graph V) (S : V → Prop) (x : V) : Prop where
  minor : Minor G H
  root : S x
  outer : ∀ a b, ¬ S a → ¬ S b → G.edge a b → H.edge a b
  front : ∀ a b, S a → ¬ S b → G.edge a b → H.edge x b

theorem Folded.first (G : Graph V) (x : V) : Folded G G (fun a => a = x) x where
  minor := selfMinor G
  root := rfl
  outer _ _ _ _ e := e
  front _ _ eq _ e := eq ▸ e

theorem Folded.more (h : Folded G H S x) (ey : H.edge x y) (ny : ¬ S y) :
    Folded G (image H (rename y x)) (fun a => S a ∨ a = y) x := by
  have xy : x ≠ y := fun e => ny (e ▸ h.root)
  constructor
  · exact .trans h.minor (.contract (H.symm ey))
  · exact .inl h.root
  · intro a b na nb e
    have ay : a ≠ y := fun eq => na (.inr eq)
    have by' : b ≠ y := fun eq => nb (.inr eq)
    have ab : a ≠ b := by rintro rfl; exact G.irr _ e
    exact ⟨ab, a, b, h.outer a b (fun t => na (.inl t)) (fun t => nb (.inl t)) e,
      rename_off ay, rename_off by'⟩
  · intro a b ha nb e
    have ns : ¬ S b := fun t => nb (.inl t)
    have by' : b ≠ y := fun eq => nb (.inr eq)
    have xb : x ≠ b := fun eq => ns (eq ▸ h.root)
    rcases ha with ha | rfl
    · exact ⟨xb, x, b, h.front a b ha ns e, rename_off xy, rename_off by'⟩
    · exact ⟨xb, a, b, h.outer a b ny ns e, rename_at _ _, rename_off by'⟩

theorem undirect (e : Kempe.Adj G.edge x y) : G.edge x y :=
  e.elim id G.symm

theorem fold_walk (w : Kempe.Walk G.edge A x y) :
    ∃ H S, Folded G H S x ∧ S y ∧ ∀ a, S a → A a := by
  induction w with
  | start hx =>
    exact ⟨_, _, Folded.first G _, rfl, fun a eq => eq.symm ▸ hx⟩
  | @step b d _ e hd ih =>
    obtain ⟨H,S,h,hb,sub⟩ := ih
    by_cases old : S d
    · exact ⟨H,S,h,old,sub⟩
    refine ⟨_, _, h.more (h.front b d hb old (undirect e)) old, .inr rfl, ?_⟩
    rintro a (ha | rfl)
    · exact sub a ha
    · exact hd

/-- 第一次碰到指定终点 y 就停下，保留最后一段边，避开被删的轮心 v。 -/
theorem stop_before (w : Kempe.Walk (cut G v).edge A x z) (xy : x ≠ y) (xv : x ≠ v) :
    (∃ u, Kempe.Walk G.edge (fun a => A a ∧ a ≠ y ∧ a ≠ v) x u ∧ G.edge u y) ∨
    Kempe.Walk G.edge (fun a => A a ∧ a ≠ y ∧ a ≠ v) x z := by
  induction w with
  | start hx => exact .inr (.start ⟨hx, xy, xv⟩)
  | @step b d _ e hd ih =>
    rcases ih with done | path
    · exact .inl done
    have edge : (cut G v).edge b d := undirect e
    by_cases dy : d = y
    · exact .inl ⟨b, path, dy ▸ edge.1⟩
    · exact .inr (path.step (.inl edge.1) ⟨hd, dy, edge.2.2⟩)

/-- 化路径为一条边，保留其他支撑之外、两个端点和轮心之间的全部旧边。 -/
theorem promote (w : Kempe.Walk (cut G v).edge A x y) (xy : x ≠ y) (xv : x ≠ v) :
    ∃ H, Minor G H ∧ H.edge x y ∧
      ∀ i j, (¬ A i ∨ i = x ∨ i = y ∨ i = v) →
        (¬ A j ∨ j = x ∨ j = y ∨ j = v) → G.edge i j → H.edge i j := by
  rcases stop_before w xy xv with ⟨u,path,last⟩ | bad
  · obtain ⟨H,S,h,hu,sub⟩ := fold_walk path
    have sy : ¬ S y := fun hy => (sub y hy).2.1 rfl
    refine ⟨H, h.minor, h.front u y hu sy last, ?_⟩
    have keep : ∀ i, (¬ A i ∨ i = x ∨ i = y ∨ i = v) → S i → i = x := by
      rintro i (hi|hi|hi|hi) si
      · exact (hi (sub i si).1).elim
      · exact hi
      · exact ((sub i si).2.1 hi).elim
      · exact ((sub i si).2.2 hi).elim
    intro i j ki kj e
    by_cases si : S i
    · have ix := keep i ki si
      have sj : ¬ S j := by
        intro h'
        have ij := ix.trans (keep j kj h').symm
        exact G.irr j (ij ▸ e)
      rw [ix]
      exact h.front i j si sj e
    by_cases sj : S j
    · rw [keep j kj sj]
      exact H.symm (h.front j i sj si (G.symm e))
    · exact h.outer i j si sj e
  · exact (bad.ends.2.1 rfl).elim

theorem lift_walk (w : Kempe.Walk (cut G v).edge B x y)
    (keep : ∀ a b, B a → B b → G.edge a b → H.edge a b) :
    Kempe.Walk (cut H v).edge B x y := by
  induction w with
  | start h => exact .start h
  | step u e hz ih =>
    have h := undirect e
    exact ih.step (.inl ⟨keep _ _ u.ends hz h.1, h.2⟩) hz

/-- 四条轮边和四条辐条，加上互不相交的两条对角走法，给出 K₅ 子式。 -/
theorem crossed_wheel_k5 (vp : G.edge v p) (vq : G.edge v q)
    (vr : G.edge v r) (vs : G.edge v s)
    (pq : G.edge p q) (qr : G.edge q r) (rs : G.edge r s) (sp : G.edge s p)
    (pr : p ≠ r) (qs : q ≠ s)
    (paths : Kempe.DisjointWalks (cut G v).edge p q r s) :
    ∃ J, Minor G J ∧ K5 J := by
  obtain ⟨A,B,ac,bd,disj⟩ := paths
  have pv : p ≠ v := by rintro rfl; exact G.irr _ vp
  have qv : q ≠ v := by rintro rfl; exact G.irr _ vq
  obtain ⟨H,m₁,diag₁,k₁⟩ := promote ac pr pv
  have bd' : Kempe.Walk (cut H v).edge B q s :=
    lift_walk bd (fun i j bi bj => k₁ i j (.inl (fun a => disj i a bi))
      (.inl (fun a => disj j a bj)))
  obtain ⟨J,m₂,diag₂,k₂⟩ := promote bd' qs qv
  have ap : ¬ B p := disj p ac.begins
  have ar : ¬ B r := disj r ac.ends
  have bq : ¬ A q := fun h => disj q h bd.begins
  have bs : ¬ A s := fun h => disj s h bd.ends
  let P := fun i => ¬ A i ∨ i = p ∨ i = r ∨ i = v
  let Q := fun i => ¬ B i ∨ i = q ∨ i = s ∨ i = v
  have kept (i j) (hi : P i ∧ Q i) (hj : P j ∧ Q j) (e : G.edge i j) : J.edge i j :=
    k₂ i j hi.2 hj.2 (k₁ i j hi.1 hj.1 e)
  have hp : P p ∧ Q p := ⟨.inr (.inl rfl), .inl ap⟩
  have hq : P q ∧ Q q := ⟨.inl bq, .inr (.inl rfl)⟩
  have hr : P r ∧ Q r := ⟨.inr (.inr (.inl rfl)), .inl ar⟩
  have hs : P s ∧ Q s := ⟨.inl bs, .inr (.inr (.inl rfl))⟩
  have hv : P v ∧ Q v := ⟨.inr (.inr (.inr rfl)), .inr (.inr (.inr rfl))⟩
  have diag := k₂ p r hp.2 hr.2 diag₁
  refine ⟨J, .trans m₁ m₂, [v,p,q,r,s], rfl, ?_⟩
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
  exact ⟨⟨kept _ _ hv hp vp, kept _ _ hv hq vq, kept _ _ hv hr vr, kept _ _ hv hs vs⟩,
    ⟨kept _ _ hp hq pq, diag, kept _ _ hp hs (G.symm sp)⟩,
    ⟨kept _ _ hq hr qr, diag₂⟩, kept _ _ hr hs rs, fun _ h => h.elim⟩

/-- 从禁子式定义的平面性直接推出四轮边界上的不交叉性。 -/
theorem four_noncrossing (pl : Planar G) (vp : G.edge v p) (vq : G.edge v q)
    (vr : G.edge v r) (vs : G.edge v s)
    (pq : G.edge p q) (qr : G.edge q r) (rs : G.edge r s) (sp : G.edge s p)
    (pr : p ≠ r) (qs : q ≠ s) :
    Kempe.Noncrossing (cut G v).edge p q r s := by
  intro paths
  obtain ⟨J,m,bad⟩ := crossed_wheel_k5 vp vq vr vs pq qr rs sp pr qs paths
  exact (pl J m).1 bad

/-! ## 五轮中的四个交替端点

剩下的一个轮上点并不一定在两条走法之外。若它在某条走法内，
便向同一走法的端点缩，免得本来互斥的两个支撑集被合到一起。
-/

theorem rename_walk {i j : V} (w : Kempe.Walk (cut G v).edge A x y)
    (stable : A i → A j) (jv : j ≠ v) :
    Kempe.Walk (cut (image G (rename i j)) v).edge A (rename i j x) (rename i j y) := by
  have keep (u) (hu : A u) : A (rename i j u) := by
    by_cases ui : u = i
    · subst u
      rw [rename_at]
      exact stable hu
    · rw [rename_off ui]
      exact hu
  have off (u) (uv : u ≠ v) : rename i j u ≠ v := by
    by_cases ui : u = i
    · rw [ui, rename_at]
      exact jv
    · rw [rename_off ui]
      exact uv
  induction w with
  | start hx => exact .start (keep _ hx)
  | @step b d _ e hd ih =>
    have edge := undirect e
    by_cases eq : rename i j b = rename i j d
    · rw [← eq]
      exact ih
    · exact ih.step (.inl ⟨⟨eq,b,d,edge.1,rfl,rfl⟩,
        off b edge.2.1, off d edge.2.2⟩) (keep _ hd)

/-- 分别覆盖 p q s t 和 q r s t 所需的两个不交叉命题中的第一个。
    这里只要求五点构成轮子，轮内外其余弦与额外邻点不受约束。 -/
theorem five_noncrossing (pl : Planar G)
    (vp : G.edge v p) (vq : G.edge v q) (vr : G.edge v r) (vs : G.edge v s) (vt : G.edge v t)
    (pq : G.edge p q) (qr : G.edge q r) (rs : G.edge r s) (st : G.edge s t) (tp : G.edge t p)
    (pr : p ≠ r) (ps : p ≠ s) (qs : q ≠ s) (qt : q ≠ t) (rt : r ≠ t) :
    Kempe.Noncrossing (cut G v).edge p q s t := by
  rintro ⟨A,B,ac,bd,disj⟩
  have rvi : v ≠ r := by rintro rfl; exact G.irr _ vr
  have qri : q ≠ r := by rintro rfl; exact G.irr _ qr
  have sri : s ≠ r := by rintro rfl; exact G.irr _ rs
  have choice : ∃ j, (j = q ∨ j = s) ∧ (A r → A j) ∧ (B r → B j) := by
    by_cases ar : A r
    · exact ⟨s, .inr rfl, fun _ => ac.ends, fun br => (disj r ar br).elim⟩
    · exact ⟨q, .inl rfl, fun a => (ar a).elim, fun _ => bd.begins⟩
  obtain ⟨j,pick,left,right⟩ := choice
  have rj : G.edge r j := pick.elim (fun h => h.symm ▸ G.symm qr) (fun h => h.symm ▸ rs)
  have jv : j ≠ v := by
    have j' : G.edge v j := pick.elim (fun h => h.symm ▸ vq) (fun h => h.symm ▸ vs)
    rintro rfl
    exact G.irr _ j'
  let H := image G (rename r j)
  have minor : Minor G H := .contract rj
  have keep (i k) (ir : i ≠ r) (kr : k ≠ r) (e : G.edge i k) : H.edge i k := by
    have ik : i ≠ k := by rintro rfl; exact G.irr _ e
    exact ⟨ik,i,k,e,rename_off ir,rename_off kr⟩
  have edge : H.edge q s := by
    rcases pick with jq | js
    · exact ⟨qs,r,s,rs,(rename_at r j).trans jq,rename_off sri⟩
    · exact ⟨qs,q,r,qr,rename_off qri,(rename_at r j).trans js⟩
  have ax := rename_walk ac left jv
  have bx := rename_walk bd right jv
  rw [rename_off pr, rename_off sri] at ax
  rw [rename_off qri, rename_off (Ne.symm rt)] at bx
  exact four_noncrossing (planarMinor pl minor)
    (keep _ _ rvi pr vp) (keep _ _ rvi qri vq)
    (keep _ _ rvi sri vs) (keep _ _ rvi rt.symm vt)
    (keep _ _ pr qri pq) edge (keep _ _ sri rt.symm st) (keep _ _ rt.symm pr tp)
    ps qt ⟨A,B,ax,bx,disj⟩

theorem reverse_walk {E : V → V → Prop} (w : Kempe.Walk E A x y) : Kempe.Walk E A y x := by
  induction w with
  | start hx => exact .start hx
  | step w e hz ih => exact ((Kempe.Walk.start hz).step e.symm w.ends).append ih

theorem five_noncrossing_both (pl : Planar G)
    (vp : G.edge v p) (vq : G.edge v q) (vr : G.edge v r) (vs : G.edge v s) (vt : G.edge v t)
    (pq : G.edge p q) (qr : G.edge q r) (rs : G.edge r s) (st : G.edge s t) (tp : G.edge t p)
    (pr : p ≠ r) (ps : p ≠ s) (qs : q ≠ s) (qt : q ≠ t) (rt : r ≠ t) :
    Kempe.Noncrossing (cut G v).edge p q s t ∧
    Kempe.Noncrossing (cut G v).edge q r s t := by
  refine ⟨five_noncrossing pl vp vq vr vs vt pq qr rs st tp pr ps qs qt rt, ?_⟩
  rintro ⟨A,B,ac,bd,disj⟩
  exact five_noncrossing pl vs vt vp vq vr st tp pq qr rs
    ps.symm qs.symm qt.symm rt.symm pr ⟨A,B,reverse_walk ac,reverse_walk bd,disj⟩

end Xinghan.Reduction

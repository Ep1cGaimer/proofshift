theorem main : Prog.Statement := by
  intro F _ E inputSize kernelSize pad_l pad_r stride dilation ceil_mode
  cases ceil_mode with
  | false => simp [New.pooling_output_shape_pad_lr, Old.pooling_output_shape_pad_lr, Old.div_rtn]
  | true =>
    simp only [New.pooling_output_shape_pad_lr, Old.pooling_output_shape_pad_lr, Old.div_rtn, eq_self, if_true, pure_eq_ok, bind_ok_right]
    generalize inputSize + pad_l + pad_r - dilation * (kernelSize - 1) - 1 = S
    rw [show S + stride - 1 = S + (stride - 1) by omega]
    cases pyFloorDiv (S + (stride - 1)) stride with
    | error e => rfl
    | ok q =>
      simp only [ok_bind, Int.add_sub_cancel]
      split <;> rfl

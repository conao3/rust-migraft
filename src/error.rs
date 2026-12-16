#[derive(Debug, thiserror::Error)]
pub enum Error {
    #[error("syntax error: {0}")]
    Syntax(String),
    #[error("unsupported DDL: {0}")]
    Unsupported(String),
    #[error("invalid schema: {0}")]
    Invalid(String),
    #[error("invalid dialect: {0} (supported: postgres)")]
    Dialect(String),
    #[error("migration rejected: {0}")]
    PlanPolicy(String),
    #[error("{0}")]
    Io(String),
    #[error("internal error: {0}")]
    Internal(String),
}

impl Error {
    pub fn exit_code(&self) -> u8 {
        match self {
            Error::Syntax(_)
            | Error::Unsupported(_)
            | Error::Invalid(_)
            | Error::Dialect(_)
            | Error::PlanPolicy(_) => 254,
            Error::Io(_) | Error::Internal(_) => 255,
        }
    }
}

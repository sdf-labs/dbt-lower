use std::env;
use std::process::ExitCode;

use dbt_asdl::Sexpr;
use miette::Report;

fn usage() {
    eprintln!("Usage: dbt-lower <parse|dump-ast> <spec.lower>");
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.len() != 2 {
        usage();
        return ExitCode::from(2);
    }

    let cmd = args[0].as_str();
    let path = args[1].as_str();

    match dbt_lower::parse_file(path) {
        Ok(spec) => match cmd {
            "parse" => {
                println!("parsed `{}` ({} declarations)", spec.name, spec.decls.len());
                ExitCode::SUCCESS
            }
            "dump-ast" => {
                println!("{}", spec.to_sexpr());
                ExitCode::SUCCESS
            }
            _ => {
                usage();
                ExitCode::from(2)
            }
        },
        Err(err) => {
            eprintln!("{:?}", Report::new(err));
            ExitCode::FAILURE
        }
    }
}
